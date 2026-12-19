import Direct300.Schedule

namespace Direct300.S9254

def slice : Slice := ⟨31718802921, 31722077468, 107740282136, 107751926083, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204660 := by decide +kernel

def plan : Schedule 31718802921 31722077468 107740282136 107751926083 :=
  .leaf slice bounds.1

end Direct300.S9254
