import Direct300.Schedule

namespace Direct300.S1903

def slice : Slice := ⟨7014853891, 7018365887, 22142993917, 22154638928, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219500 := by decide +kernel

def plan : Schedule 7014853891 7018365887 22142993917 22154638928 :=
  .leaf slice bounds.1

end Direct300.S1903
