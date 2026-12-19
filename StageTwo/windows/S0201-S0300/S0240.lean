import Direct300.Schedule

namespace Direct300.S0240

def slice : Slice := ⟨979578058, 983461274, 2785199157, 2796859423, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242701 := by decide +kernel

def plan : Schedule 979578058 983461274 2785199157 2796859423 :=
  .leaf slice bounds.1

end Direct300.S0240
