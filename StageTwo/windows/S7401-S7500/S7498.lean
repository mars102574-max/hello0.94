import Direct300.Schedule

namespace Direct300.S7498

def slice : Slice := ⟨25943577137, 25946881407, 87293506978, 87305150927, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206517 := by decide +kernel

def plan : Schedule 25943577137 25946881407 87293506978 87305150927 :=
  .leaf slice bounds.1

end Direct300.S7498
