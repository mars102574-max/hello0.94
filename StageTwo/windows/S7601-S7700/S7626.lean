import Direct300.Schedule

namespace Direct300.S7626

def slice : Slice := ⟨26366370191, 26369672050, 88783932504, 88795576451, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206367 := by decide +kernel

def plan : Schedule 26366370191 26369672050 88783932504 88795576451 :=
  .leaf slice bounds.1

end Direct300.S7626
