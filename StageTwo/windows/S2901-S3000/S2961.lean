import Direct300.Schedule

namespace Direct300.S2961

def slice : Slice := ⟨10690813916, 10694256305, 34463413892, 34475058902, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215150 := by decide +kernel

def plan : Schedule 10690813916 10694256305 34463413892 34475058902 :=
  .leaf slice bounds.1

end Direct300.S2961
