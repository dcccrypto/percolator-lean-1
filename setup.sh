set -eux
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL
sudo fallocate -l 24G /swap2; sudo chmod 600 /swap2; sudo mkswap /swap2 >/dev/null; sudo swapon /swap2
free -g; nproc
