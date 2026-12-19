import Direct300.Schedule

namespace Direct300.S7499

def slice : Slice := ⟨25946881407, 25950185659, 87305150927, 87316794879, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206516 := by decide +kernel

def plan : Schedule 25946881407 25950185659 87305150927 87316794879 :=
  .leaf slice bounds.1

end Direct300.S7499
