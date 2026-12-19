import Direct300.Schedule

namespace Direct300.S4687

def slice : Slice := ⟨16567359949, 16570732527, 54562365200, 54574009148, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210787 := by decide +kernel

def plan : Schedule 16567359949 16570732527 54562365200 54574009148 :=
  .leaf slice bounds.1

end Direct300.S4687
