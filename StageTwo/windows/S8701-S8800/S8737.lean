import Direct300.Schedule

namespace Direct300.S8737

def slice : Slice := ⟨30023793650, 30027076266, 101720360293, 101732004241, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205164 := by decide +kernel

def plan : Schedule 30023793650 30027076266 101720360293 101732004241 :=
  .leaf slice bounds.1

end Direct300.S8737
