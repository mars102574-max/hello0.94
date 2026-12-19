import Direct300.Schedule

namespace Direct300.S6292

def slice : Slice := ⟨21943914699, 21947244145, 73250903996, 73262547946, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208091 := by decide +kernel

def plan : Schedule 21943914699 21947244145 73250903996 73262547946 :=
  .leaf slice bounds.1

end Direct300.S6292
