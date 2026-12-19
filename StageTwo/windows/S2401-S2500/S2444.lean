import Direct300.Schedule

namespace Direct300.S2444

def slice : Slice := ⟨8903629120, 8907101387, 28442944018, 28454589029, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217017 := by decide +kernel

def plan : Schedule 8903629120 8907101387 28442944018 28454589029 :=
  .leaf slice bounds.1

end Direct300.S2444
