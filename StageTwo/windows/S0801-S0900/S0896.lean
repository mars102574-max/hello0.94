import Direct300.Schedule

namespace Direct300.S0896

def slice : Slice := ⟨3424952484, 3428585521, 10420355286, 10431987257, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227065 := by decide +kernel

def plan : Schedule 3424952484 3428585521 10420355286 10431987257 :=
  .leaf slice bounds.1

end Direct300.S0896
