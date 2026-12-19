import Direct300.Schedule

namespace Direct300.S7306

def slice : Slice := ⟨25308801794, 25312109765, 85057868691, 85069512640, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206749 := by decide +kernel

def plan : Schedule 25308801794 25312109765 85057868691 85069512640 :=
  .leaf slice bounds.1

end Direct300.S7306
