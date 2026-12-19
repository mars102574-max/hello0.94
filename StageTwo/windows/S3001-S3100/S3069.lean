import Direct300.Schedule

namespace Direct300.S3069

def slice : Slice := ⟨11062294545, 11065731412, 35721074911, 35732719922, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214805 := by decide +kernel

def plan : Schedule 11062294545 11065731412 35721074911 35732719922 :=
  .leaf slice bounds.1

end Direct300.S3069
