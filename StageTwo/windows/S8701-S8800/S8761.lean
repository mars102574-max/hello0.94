import Direct300.Schedule

namespace Direct300.S8761

def slice : Slice := ⟨30102572000, 30105854230, 101999815078, 102011459027, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205140 := by decide +kernel

def plan : Schedule 30102572000 30105854230 101999815078 102011459027 :=
  .leaf slice bounds.1

end Direct300.S8761
