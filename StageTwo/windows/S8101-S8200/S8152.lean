import Direct300.Schedule

namespace Direct300.S8152

def slice : Slice := ⟨28100633853, 28103926248, 94908649889, 94920293840, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205775 := by decide +kernel

def plan : Schedule 28100633853 28103926248 94908649889 94920293840 :=
  .leaf slice bounds.1

end Direct300.S8152
