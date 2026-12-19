import Direct300.Schedule

namespace Direct300.S2693

def slice : Slice := ⟨9766309297, 9769766395, 31342551364, 31354196376, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216069 := by decide +kernel

def plan : Schedule 9766309297 9769766395 31342551364 31354196376 :=
  .leaf slice bounds.1

end Direct300.S2693
