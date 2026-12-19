import Direct300.Schedule

namespace Direct300.S5026

def slice : Slice := ⟨17708896746, 17712258997, 58509664049, 58521307995, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210141 := by decide +kernel

def plan : Schedule 17708896746 17712258997 58509664049 58521307995 :=
  .leaf slice bounds.1

end Direct300.S5026
