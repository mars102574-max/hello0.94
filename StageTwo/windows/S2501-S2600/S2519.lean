import Direct300.Schedule

namespace Direct300.S2519

def slice : Slice := ⟨9163872772, 9167340299, 29316319725, 29327964735, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216721 := by decide +kernel

def plan : Schedule 9163872772 9167340299 29316319725 29327964735 :=
  .leaf slice bounds.1

end Direct300.S2519
