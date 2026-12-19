import Direct300.Schedule

namespace Direct300.S7757

def slice : Slice := ⟨26798755899, 26802055337, 90309289874, 90320933824, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206215 := by decide +kernel

def plan : Schedule 26798755899 26802055337 90309289874 90320933824 :=
  .leaf slice bounds.1

end Direct300.S7757
