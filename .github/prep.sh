set -eux
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL
df -h / /mnt || true
g=$(df --output=avail -BG / | tail -1 | tr -dc 0-9); g=$((g - 25)); [ $g -gt 44 ] && g=44; [ $g -lt 8 ] && g=8
sudo fallocate -l ${g}G /swap2; sudo chmod 600 /swap2; sudo mkswap /swap2 >/dev/null; sudo swapon /swap2
free -g; nproc; grep -m1 'model name' /proc/cpuinfo
