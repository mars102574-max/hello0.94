import Direct300.Schedule

namespace Direct300.S4741

def slice : Slice := ⟨16749434087, 16752804968, 55191138466, 55202782418, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210681 := by decide +kernel

def plan : Schedule 16749434087 16752804968 55191138466 55202782418 :=
  .leaf slice bounds.1

end Direct300.S4741
