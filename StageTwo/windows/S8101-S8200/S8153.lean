import Direct300.Schedule

namespace Direct300.S8153

def slice : Slice := ⟨28103926248, 28107218625, 94920293840, 94931937788, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205774 := by decide +kernel

def plan : Schedule 28103926248 28107218625 94920293840 94931937788 :=
  .leaf slice bounds.1

end Direct300.S8153
