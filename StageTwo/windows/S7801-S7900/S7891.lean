import Direct300.Schedule

namespace Direct300.S7891

def slice : Slice := ⟨27240718324, 27244015330, 91869579093, 91881223044, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206063 := by decide +kernel

def plan : Schedule 27240718324 27244015330 91869579093 91881223044 :=
  .leaf slice bounds.1

end Direct300.S7891
