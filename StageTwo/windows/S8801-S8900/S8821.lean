import Direct300.Schedule

namespace Direct300.S8821

def slice : Slice := ⟨30299477475, 30302758745, 102698452044, 102710095991, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205080 := by decide +kernel

def plan : Schedule 30299477475 30302758745 102698452044 102710095991 :=
  .leaf slice bounds.1

end Direct300.S8821
