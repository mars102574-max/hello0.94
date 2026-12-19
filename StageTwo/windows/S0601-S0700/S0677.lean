import Direct300.Schedule

namespace Direct300.S0677

def slice : Slice := ⟨2624231531, 2627913273, 7872953940, 7884585908, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230109 := by decide +kernel

def plan : Schedule 2624231531 2627913273 7872953940 7884585908 :=
  .leaf slice bounds.1

end Direct300.S0677
