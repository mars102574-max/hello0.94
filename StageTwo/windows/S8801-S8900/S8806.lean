import Direct300.Schedule

namespace Direct300.S8806

def slice : Slice := ⟨30250256501, 30253538011, 102523792800, 102535436749, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205095 := by decide +kernel

def plan : Schedule 30250256501 30253538011 102523792800 102535436749 :=
  .leaf slice bounds.1

end Direct300.S8806
