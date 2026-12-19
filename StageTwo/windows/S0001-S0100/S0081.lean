import Direct300.Schedule

namespace Direct300.S0081

def slice : Slice := ⟨347733860, 351769181, 931380741, 942835019, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 252208 := by decide +kernel

def plan : Schedule 347733860 351769181 931380741 942835019 :=
  .leaf slice bounds.1

end Direct300.S0081
