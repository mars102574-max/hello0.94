import Direct300.Schedule

namespace Direct300.S1186

def slice : Slice := ⟨4471319595, 4474905138, 13793626475, 13805258444, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224097 := by decide +kernel

def plan : Schedule 4471319595 4474905138 13793626475 13805258444 :=
  .leaf slice bounds.1

end Direct300.S1186
