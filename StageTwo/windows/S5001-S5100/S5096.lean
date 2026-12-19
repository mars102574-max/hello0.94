import Direct300.Schedule

namespace Direct300.S5096

def slice : Slice := ⟨17944183890, 17947544104, 59324740507, 59336384457, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210014 := by decide +kernel

def plan : Schedule 17944183890 17947544104 59324740507 59336384457 :=
  .leaf slice bounds.1

end Direct300.S5096
