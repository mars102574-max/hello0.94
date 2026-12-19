import Direct300.Schedule

namespace Direct300.S7775

def slice : Slice := ⟨26858142978, 26861442087, 90518880963, 90530524915, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206195 := by decide +kernel

def plan : Schedule 26858142978 26861442087 90518880963 90530524915 :=
  .leaf slice bounds.1

end Direct300.S7775
