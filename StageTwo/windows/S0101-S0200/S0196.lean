import Direct300.Schedule

namespace Direct300.S0196

def slice : Slice := ⟨807849476, 811772680, 2272147440, 2283807706, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 245201 := by decide +kernel

def plan : Schedule 807849476 811772680 2272147440 2283807706 :=
  .leaf slice bounds.1

end Direct300.S0196
