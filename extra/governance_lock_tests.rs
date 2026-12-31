
#[test]
fn story_b() {
    // coins that vote in the last slot of the voting, on a proposal that passes at once
    let mut w = World::new();
    let voter = w.voter.insecure_clone();
    let payer = w.payer.insecure_clone();
    let vault = Address::new_from_array(
        w.svm.get_account(&w.realm).unwrap().data[REALM_VAULT..REALM_VAULT + 32].try_into().unwrap());
    let coins = create_tok_acc(&mut w.svm, &w.mint, &voter.pubkey(), 0);
    let prop = w.create_proposal();
    let (record, _) = Address::find_program_address(&[b"govr", prop.as_ref(), voter.pubkey().as_ref()], &w.gov);
    let voting_end = read_u64(&w.svm, &prop, PROP_VOTING_END);
    set_slot(&mut w.svm, voting_end - 1);
    w.accepts(w.cast_vote_ix(prop, record), &voter);
    send_ok(&mut w.svm, Instruction::new_with_bytes(w.gov, &[5], vec![
        AccountMeta::new(prop, false),
        AccountMeta::new_readonly(w.realm, false),
        AccountMeta::new_readonly(w.mint, false),
    ]), &payer, &[&payer]);
    for slot in voting_end - 1..voting_end - 1 + 100 {
        set_slot(&mut w.svm, slot);
        w.rejects(unlock_ix(&w, voter.pubkey(), coins, vault, 1), &voter, STILL_LOCKED, "one coin too early");
    }
    set_slot(&mut w.svm, voting_end - 1 + 100);
    w.accepts(unlock_ix(&w, voter.pubkey(), coins, vault, VOTES), &voter);
    println!("story_b: locked in every slot from the vote for 100 slots, free after");
}
