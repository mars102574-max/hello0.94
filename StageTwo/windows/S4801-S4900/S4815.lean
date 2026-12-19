import Direct300.Schedule

namespace Direct300.S4815

def slice : Slice := ⟨16998795277, 17002163864, 56052790723, 56064434673, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210537 := by decide +kernel

def plan : Schedule 16998795277 17002163864 56052790723 56064434673 :=
  .leaf slice bounds.1

end Direct300.S4815
