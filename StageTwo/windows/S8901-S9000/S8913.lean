import Direct300.Schedule

namespace Direct300.S8913

def slice : Slice := ⟨30601287914, 30604567727, 103769695388, 103781339339, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204989 := by decide +kernel

def plan : Schedule 30601287914 30604567727 103769695388 103781339339 :=
  .leaf slice bounds.1

end Direct300.S8913
