import sys
r=sys.argv[1]
def sub(f,a,b,n=1):
    s=open(r+f).read(); assert s.count(a)>=1,(f,a); open(r+f,'w').write(s.replace(a,b,n))
m='/src/bank/builtins/core_bpf_migration/mod.rs'
sub(m,'AccountSharedData::new_data(lamports, &state, &bpf_loader_upgradeable::id())?','AccountSharedData::new_data(lamports, &state, &bpf_loader_upgradeable::id()).unwrap()')
s=open(r+m).read(); i=s.index('let mut account = AccountSharedData::new_data_with_space('); j=s.index(')?;',i); open(r+m,'w').write(s[:j]+').unwrap();'+s[j+3:])
f='/src/sysvar_account.rs'; s=open(r+f).read(); i=s.index('    let mut account = AccountSharedData::new_data_with_space('); j=s.index('T::id()));',i)+len('T::id()));')
open(r+f,'w').write(s[:i]+'''    let mut data = wincode::config::serialize(sysvar, solana_account::WINCODE_CONFIG).unwrap();
    data.resize(required_data_len(&T::id(), serialized_len), 0);
    let mut account = AccountSharedData::from(solana_account::Account { lamports, data, owner: sysvar::id(), executable: false, rent_epoch: 0 });'''+s[j:])
