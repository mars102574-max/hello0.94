import Direct300.Schedule

namespace Direct300.S9015

def slice : Slice := ⟨30935747975, 30939026190, 104957378227, 104969022176, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204889 := by decide +kernel

def plan : Schedule 30935747975 30939026190 104957378227 104969022176 :=
  .leaf slice bounds.1

end Direct300.S9015
