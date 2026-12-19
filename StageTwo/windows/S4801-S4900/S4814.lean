import Direct300.Schedule

namespace Direct300.S4814

def slice : Slice := ⟨16995426659, 16998795277, 56041146772, 56052790723, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210539 := by decide +kernel

def plan : Schedule 16995426659 16998795277 56041146772 56052790723 :=
  .leaf slice bounds.1

end Direct300.S4814
