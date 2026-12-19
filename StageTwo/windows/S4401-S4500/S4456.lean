import Direct300.Schedule

namespace Direct300.S4456

def slice : Slice := ⟨15787430793, 15790810884, 51872612888, 51884256835, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211256 := by decide +kernel

def plan : Schedule 15787430793 15790810884 51872612888 51884256835 :=
  .leaf slice bounds.1

end Direct300.S4456
