import Direct300.Schedule

namespace Direct300.S1902

def slice : Slice := ⟨7011341811, 7014853891, 22131348907, 22142993917, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219505 := by decide +kernel

def plan : Schedule 7011341811 7014853891 22131348907 22142993917 :=
  .leaf slice bounds.1

end Direct300.S1902
