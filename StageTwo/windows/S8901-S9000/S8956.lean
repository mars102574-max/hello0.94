import Direct300.Schedule

namespace Direct300.S8956

def slice : Slice := ⟨30742305656, 30745584793, 104270385211, 104282029160, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204947 := by decide +kernel

def plan : Schedule 30742305656 30745584793 104270385211 104282029160 :=
  .leaf slice bounds.1

end Direct300.S8956
