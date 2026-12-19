import Direct300.Schedule

namespace Direct300.S8399

def slice : Slice := ⟨28913333654, 28916621830, 97784705392, 97796349341, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205511 := by decide +kernel

def plan : Schedule 28913333654 28916621830 97784705392 97796349341 :=
  .leaf slice bounds.1

end Direct300.S8399
