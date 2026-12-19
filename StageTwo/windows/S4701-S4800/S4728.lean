import Direct300.Schedule

namespace Direct300.S4728

def slice : Slice := ⟨16705609797, 16708981085, 55039767123, 55051411076, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 210706 := by decide +kernel

def plan : Schedule 16705609797 16708981085 55039767123 55051411076 :=
  .leaf slice bounds.1

end Direct300.S4728
