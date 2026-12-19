import Direct300.Schedule

namespace Direct300.S5097

def slice : Slice := ⟨17947544104, 17950904289, 59336384457, 59348028406, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210012 := by decide +kernel

def plan : Schedule 17947544104 17950904289 59336384457 59348028406 :=
  .leaf slice bounds.1

end Direct300.S5097
