import Direct300.Schedule

namespace Direct300.S8403

def slice : Slice := ⟨28926486258, 28929774367, 97831281192, 97842925141, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205507 := by decide +kernel

def plan : Schedule 28926486258 28929774367 97831281192 97842925141 :=
  .leaf slice bounds.1

end Direct300.S8403
