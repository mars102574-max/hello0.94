import Direct300.Schedule

namespace Direct300.S4976

def slice : Slice := ⟨17540746611, 17544110338, 57927466578, 57939110528, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210233 := by decide +kernel

def plan : Schedule 17540746611 17544110338 57927466578 57939110528 :=
  .leaf slice bounds.1

end Direct300.S4976
