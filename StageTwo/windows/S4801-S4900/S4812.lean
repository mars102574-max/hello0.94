import Direct300.Schedule

namespace Direct300.S4812

def slice : Slice := ⟨16988689332, 16992058011, 56017858874, 56029502824, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210543 := by decide +kernel

def plan : Schedule 16988689332 16992058011 56017858874 56029502824 :=
  .leaf slice bounds.1

end Direct300.S4812
