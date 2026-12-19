import Direct300.Schedule

namespace Direct300.S6856

def slice : Slice := ⟨23818185520, 23821502595, 79818091460, 79829735410, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207318 := by decide +kernel

def plan : Schedule 23818185520 23821502595 79818091460 79829735410 :=
  .leaf slice bounds.1

end Direct300.S6856
