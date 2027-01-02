set -eu
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
rustup toolchain install 1.97.1 --profile minimal >/dev/null 2>&1 || true
git clone -q https://github.com/aeyakovenko/percolator-lean w
git -C w checkout -q "$MAIN"
mkdir -p w/build out
python3 game/fit.py w
sudo fallocate -l 12G /mnt/sw && sudo chmod 600 /mnt/sw && sudo mkswap /mnt/sw >/dev/null && sudo swapon /mnt/sw
