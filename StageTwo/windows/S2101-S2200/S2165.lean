import Direct300.Schedule

namespace Direct300.S2165

def slice : Slice := ⟨7932246286, 7935737689, 25193986389, 25205631397, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218213 := by decide +kernel

def plan : Schedule 7932246286 7935737689 25193986389 25205631397 :=
  .leaf slice bounds.1

end Direct300.S2165
