import Direct300.Schedule

namespace Direct300.S8724

def slice : Slice := ⟨29981118172, 29984400998, 101568988950, 101580632899, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205177 := by decide +kernel

def plan : Schedule 29981118172 29984400998 101568988950 101580632899 :=
  .leaf slice bounds.1

end Direct300.S8724
