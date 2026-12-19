import Direct300.Schedule

namespace Direct300.S4695

def slice : Slice := ⟨16594339691, 16597712016, 54655516795, 54667160742, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210771 := by decide +kernel

def plan : Schedule 16594339691 16597712016 54655516795 54667160742 :=
  .leaf slice bounds.1

end Direct300.S4695
