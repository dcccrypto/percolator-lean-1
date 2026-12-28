# The compiles share a memory fence below the machine's memory, so that swapping does not cut the runner off.
set -eux
grep -qw memory /sys/fs/cgroup/cgroup.subtree_control || echo +memory | sudo tee /sys/fs/cgroup/cgroup.subtree_control
sudo mkdir -p /sys/fs/cgroup/lean
echo 13200M | sudo tee /sys/fs/cgroup/lean/memory.max
echo max | sudo tee /sys/fs/cgroup/lean/memory.swap.max
