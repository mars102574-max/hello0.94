import Direct300.Schedule

namespace Direct300.S6050

def slice : Slice := ⟨21137503289, 21140838418, 70433068238, 70444712190, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208446 := by decide +kernel

def plan : Schedule 21137503289 21140838418 70433068238 70444712190 :=
  .leaf slice bounds.1

end Direct300.S6050
