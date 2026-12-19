import Direct300.Schedule

namespace Direct300.S4686

def slice : Slice := ⟨16563987339, 16567359949, 54550721252, 54562365200, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210789 := by decide +kernel

def plan : Schedule 16563987339 16567359949 54550721252 54562365200 :=
  .leaf slice bounds.1

end Direct300.S4686
