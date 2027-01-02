# the repo at MAIN in w, with the game in its runner and the files that are known; "light" leaves the compilers out
set -eu
if [ "${1:-}" != light ]; then
  curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
  echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
  rustup toolchain install 1.97.1 --profile minimal >/dev/null 2>&1 || true
  sudo fallocate -l 12G /mnt/sw && sudo chmod 600 /mnt/sw && sudo mkswap /mnt/sw >/dev/null && sudo swapon /mnt/sw
fi
git clone -q https://github.com/aeyakovenko/percolator-lean w
git -C w checkout -q "$MAIN"
mkdir -p w/build out
cp prebuilt/*.so w/build/
python3 game/fit.py w
