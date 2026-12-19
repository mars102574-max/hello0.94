import Direct300.Schedule

namespace Direct300.S7939

def slice : Slice := ⟨27398954360, 27402250506, 92428488667, 92440132617, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206010 := by decide +kernel

def plan : Schedule 27398954360 27402250506 92428488667 92440132617 :=
  .leaf slice bounds.1

end Direct300.S7939
