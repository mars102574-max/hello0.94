import Direct300.Schedule

namespace Direct300.S5257

def slice : Slice := ⟨18484810304, 18488165944, 61199416360, 61211060310, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209728 := by decide +kernel

def plan : Schedule 18484810304 18488165944 61199416360 61211060310 :=
  .leaf slice bounds.1

end Direct300.S5257
