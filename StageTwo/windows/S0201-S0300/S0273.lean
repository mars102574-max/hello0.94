import Direct300.Schedule

namespace Direct300.S0273

def slice : Slice := ⟨1107314197, 1111172396, 3169987946, 3181648210, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 241138 := by decide +kernel

def plan : Schedule 1107314197 1111172396 3169987946 3181648210 :=
  .leaf slice bounds.1

end Direct300.S0273
