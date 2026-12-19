import Direct300.Schedule

namespace Direct300.S4576

def slice : Slice := ⟨16192805317, 16196181454, 53269886815, 53281530764, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211009 := by decide +kernel

def plan : Schedule 16192805317 16196181454 53269886815 53281530764 :=
  .leaf slice bounds.1

end Direct300.S4576
