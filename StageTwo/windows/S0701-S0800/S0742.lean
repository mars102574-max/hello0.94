import Direct300.Schedule

namespace Direct300.S0742

def slice : Slice := ⟨2863021814, 2866687486, 8629031963, 8640663934, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229105 := by decide +kernel

def plan : Schedule 2863021814 2866687486 8629031963 8640663934 :=
  .leaf slice bounds.1

end Direct300.S0742
