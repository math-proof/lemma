import regex as re
from std.cpp.gcc import instance as lib, MatrixI, String
from std import Object, computed
from std.sets import Range, Union, EmptySet
# pip install Levenshtein
import std, json, math, random, unicodedata#, Levenshtein  
from functools import reduce
from collections import defaultdict
from enum import unique, Enum
from queue import PriorityQueue
from random import shuffle

nucleotide_correction_mapping = {}
nucleotide_correction_mapping['E'] = 'C'
nucleotide_correction_mapping['F'] = 'T'
nucleotide_correction_mapping['J'] = 'T'
nucleotide_correction_mapping['L'] = 'G'
nucleotide_correction_mapping['O'] = 'G'
nucleotide_correction_mapping['P'] = 'A'
nucleotide_correction_mapping['Q'] = 'G'
nucleotide_correction_mapping['X'] = 'A'
nucleotide_correction_mapping['Z'] = 'C'
nucleotide_correction_mapping['e'] = 'c'
nucleotide_correction_mapping['f'] = 't'
nucleotide_correction_mapping['j'] = 'g'
nucleotide_correction_mapping['l'] = 'c'
nucleotide_correction_mapping['o'] = 'a'
nucleotide_correction_mapping['p'] = 'g'
nucleotide_correction_mapping['q'] = 'g'
nucleotide_correction_mapping['x'] = 't'
nucleotide_correction_mapping['z'] = 'a'

def debug(*args):
    raise Exception(' '.join([str(arg) for arg in args]))

def look_behind(string, i, ch):
    for j in range(i - 1, -1, -1):
        if string[j] == ch:
            return True

    return False

def look_ahead(string, i, ch):
    for j in range(i + 1, len(string)):
        if string[j] == ch:
            return True

    return False

def is_legal_char(string, i):
    ch = string[i]

    if re.match('[a-zA-Z]', ch):
        return True

    if ch == ')':
        return look_behind(string, i, '(')

    if ch == '(':
        return look_ahead(string, i, ')')

    if ch == ']':
        return look_behind(string, i, '[')

    if ch == '[':
        return look_ahead(string, i, ']')

    if ch == '\n':
        if i:
            ch = string[i - 1]
            if re.match('[a-zA-Z]', ch):
                return True

            if ch == ')':
                if look_behind(string, i, '('):
                    return True

            if ch == ']':
                if look_behind(string, i, '['):
                    return True

        if i + 1 < len(string):
            ch = string[i + 1]
            if re.match('[a-zA-Z]', ch):
                return True

            if ch == '(':
                if look_ahead(string, i, ')'):
                    return True

            if ch == '[':
                if look_ahead(string, i, ']'):
                    return True
    #sequence with repetition
    if i:
        if ch.isdigit():
            for j in range(i - 1, 0, -1):
                if string[j] == ')':
                    return look_behind(string, j, '(')

                if string[j] == ']':
                    return look_behind(string, j, '[')

                if not string[j].isdigit():
                    return False
        elif ch.isspace():
            if string[i - 1].isalpha() and i + 2 < len(string) and ch == string[i + 1] and string[i + 2].isalpha() or \
            ch == string[i - 1] and i + 1 < len(string) and string[i + 1].isalpha() and i >= 2 and string[i - 2].isalpha():
                return True

    return False

lib.ahocorasick_ner_en[String] = MatrixI

lib.ahocorasick_reinitialize_en[()] = None    

def delete_codon_by_criteria(codon, criteria):
    delete_indices = []
    for i, seq in enumerate(codon):
        if criteria(seq):
            delete_indices.append(i)                

    delete_indices.reverse()

    for i in delete_indices:
        del codon[i]


class Sequence:
    is_Sequence = True

    def __new__(cls, tagger, row, col, lineStart, lineStop, offsetStart, offsetStop, start):
        self = object.__new__(cls)
        self.tagger = tagger

        textCell = self.text[row][col]
        if lineStop > len(textCell):
            return

        if offsetStop > len(textCell[lineStop - 1]):
            return

        self.row = row
        self.col = col
        self.lineStop = lineStop
        self.lineStart = lineStart
        self.offsetStart = offsetStart 
        self.offsetStop = offsetStop
        self.start = start
        return self

    def is_illegal_seq_id(self, id_start):
        tagger = self.tagger
        id_row, id_col = tagger.physical_index_inputs[id_start][:2]

        row = self.row
        col = self.col
        if id_row > row:
            for row in range(row + 1, id_row + 1):
                if any(tagger.sequence_tag[j] for j in range(*tagger.interval_by_cell_coordinates(row, col))):
                    return True

        elif id_row < row:
            for row in range(id_row, row):
                if any(tagger.sequence_tag[j] for j in range(*tagger.interval_by_cell_coordinates(row, col))):
                    return True
        else:
            if id_col < col:
                ...
            elif id_col > col:
                if tagger.has_seq_id_header_in_cell(id_row, id_col):
                    for col in range(col + 1, id_col):
                        if any(LexiconTrait.is_header(tagger.lexicon_input[j]) for j in range(*tagger.interval_by_cell_coordinates(id_row, col))):
                            return True
            else:
                ...            

    @staticmethod
    def get_id_info(tagger, id_start_vote, used):
        items = [*id_start_vote.items()]
        items.sort(key=lambda pair: pair[1], reverse=True)

        while items:
            (id_start, count), *items = items
            if id_start < 0:
                return

            index = tagger.coordinates(id_start)
            if index not in used:
                break

        used.add(index)
        row, col, line, offsetStart = index
        return Object(
            row=row, 
            col=col, 
            lineStart=line, 
            lineStop=line + 1,
            offsetStart=offsetStart,
            offsetStop=offsetStart + 1)

    @property
    def rowStart(self):
        return self.row

    @property
    def rowStop(self):
        return self.row + 1

    @property
    def idText(self):
        if not self.id:
            return

        text = self.text
        self = self.id
        [*lines] = text[self.row][self.col][self.lineStart:self.lineStop]
        lines[-1] = lines[-1][:self.offsetStop]
        lines[0] = lines[0][self.offsetStart:]
        return '\n'.join(lines)

    def _decode_relation_ptr(self, id_start_vote):
        relation_score, relation_index = self.tagger.relation_score, self.tagger.relation_index        
        count = 0
        for i in range(self.start, self.stop):
            for score, index in zip(relation_score[i], relation_index[i]):
                index = self.tagger.digit_indices[index]

                if self.tagger.codon_type[index] or self.tagger.sequence_tag[index]:
                    continue

                id_start_vote[index] += score

            count += 1

        return count

    def decode_relation_ptr(self):
        id_start_vote = defaultdict(float)
        count = self._decode_relation_ptr(id_start_vote)
        for key in id_start_vote:
            id_start_vote[key] /= count

        return id_start_vote

    def compareTo(self, i):
        if self.stop <= i:
            return -1
        if self.start > i:
            return 1
        return 0

    def compareToRange(self, ranges):
        start, stop = ranges

        if self.stop <= start:
            return -1
        if self.start >= stop:
            return 1
        return 0

    def __delattr__(self, attr):
        del self.__dict__[attr]
        if attr == 'stop':
            del self.__dict__['seq_length']

    @computed
    def type_score(self):
        return self.tagger.type_score[self.start:self.stop].sum(axis=0)

    @property
    def type(self):
        type = self.type_score.argmax()
        return 2 if not type else type

    @computed
    def text(self):
        return self.tagger.text

    def _eval_start(self):
        start = 0
        for row in range(self.row):
            start += self.tagger[row].seq_length
        return start + self.tagger[self.row].indexOf(self.col, self.lineStart, self.offsetStart)

    @computed
    def stop(self):
        return self.start + self.seq_length

    @computed
    def seq_length(self):
        lines = self.text[self.row][self.col]
        length = self.offsetStop - self.offsetStart
        for line in range(self.lineStart, self.lineStop - 1):
            length += len(lines[line]) + 1
        return length

    @computed
    def textSelected(self):
        [*lines] = self.text[self.row][self.col][self.lineStart:self.lineStop]
        lines[-1] = lines[-1][:self.offsetStop]
        lines[0] = lines[0][self.offsetStart:]
        return lines

    @computed
    def textSelectedJoined(self):
        return '\n'.join(self.textSelected)

    @computed
    def seq_length_alpha(self):
        return len(re.sub('[^a-zA-Z]+', '', self.textSelectedJoined))

    def update_data(self):
        if 'seq_length' in self.__dict__:
            self.__dict__['seq_length'] += 1

        if 'stop' in self.__dict__:
            self.__dict__['stop'] += 1

        if 'type_score' in self.__dict__:
            self.type_score += self.tagger.type_score[self.stop - 1]

        if 'textSelected' in self.__dict__:
            textSelected = self.__dict__['textSelected']
            ch = self.tagger.unicode[self.stop - 1]
            if ch == '\n':
                textSelected.append('')
            else:
                textSelected[-1] += self.tagger.unicode[self.stop - 1]


    def increment(self):
        if self.offsetStop == len(self.text[self.row][self.col][self.lineStop - 1]):

            if self.lineStop == len(self.text[self.row][self.col]):
                col = self.col
                col += 1
                row = self.row

                start = self.stop
                while row < len(self.text):
                    while col < len(self.text[row]):
                        if self.tagger.unicode[start] == '\t':
                            start += 1

                        seq = Sequence(self.tagger, row, col, 0, 1, 0, 1, start=start)
                        if seq is not None:
                            break
                        col += 1
                    else:
                        row += 1
                        col = 0
                        continue
                    break

                if seq is None:
                    return self

                return DiscontinuousSequence(self, seq)

            self.lineStop += 1
            self.offsetStop = 0

            self.update_data()

            return self.increment()

        self.offsetStop += 1
        self.update_data()

        return self

    def decrement(self):
        if self.offsetStop == 1:
            raise
            if self.lineStop == len(self.text[self.row][self.col]):
                col = self.col                
                if col + 1 < len(self.text[self.row]):
                    seq = Sequence(self.tagger, self.row, col + 1, 0, 1, 0, 1, start=self.stop)
                    assert seq
                else:
                    row = self.row
                    seq = Sequence(self.tagger, row + 1, 0, 0, 1, 0, 1, start=self.stop)
                    assert seq
                return DiscontinuousSequence(self, seq)

            else:
                self.lineStop += 1
                self.offsetStop = 1
        else:
            self.offsetStop -= 1

        return self

    def insert_id(self, row, col, line, offsetStart):
        id = Object(
            row=row, 
            col=col, 
            lineStart=line, 
            lineStop=line + 1,
            offsetStart=offsetStart,
            offsetStop=offsetStart + 1)

        row = id.row
        col = id.col
        lineStop = id.lineStop

        offsetStop = id.offsetStop

        lastLine = self.text[row][col][lineStop - 1]
        while offsetStop < len(lastLine):

            next_char = lastLine[offsetStop]
            if next_char.isdigit():
                offsetStop += 1
            elif next_char == ' ':
                if offsetStop + 1 < len(lastLine):
                    next_next_char = lastLine[offsetStop + 1]
                    if next_next_char.isdigit():
                        offsetStop += 1
                    else:
                        break
                else:
                    break
            elif next_char == '-':
                return
            else:
                break

        id.offsetStop = offsetStop

        self.id = id
        return True

    @computed
    def unicode(self):
        return '\n'.join(self.textSelected)

    def __str__(self):
        return '\n'.join(self.textSelected)

    __repr__ = __str__

    def set_next(self, next, score=None):
        if next.is_Sequence and self.row == next.row and self.col == next.col:
            if self.stop + 1 == next.start:
                if 'seq_length' in self.__dict__:
                    self.__dict__['seq_length'] += next.seq_length + 1

                if 'textSelected' in self.__dict__:
                    textSelected = self.__dict__['textSelected']
                    if self.lineStop == next.lineStart:
                        textSelected += next.textSelected
                    else:
                        assert self.lineStop == next.lineStart + 1
                        textSelected[-1] += self.tagger.unicode[self.stop] + next.textSelected[0]
                        textSelected += next.textSelected[1:]

                if 'type_score' in self.__dict__:
                    self.type_score += self.tagger.type_score[self.stop] + next.type_score

                if 'stop' in self.__dict__:
                    self.__dict__['stop'] += next.seq_length + 1

                self.lineStop = next.lineStop
                self.offsetStop = next.offsetStop
                return self
            elif self.stop + 2 == next.start and self.tagger.unicode[self.stop] not in ('\n', '\t', '\v') and self.tagger.unicode[self.stop + 1] == '\n':
                if 'seq_length' in self.__dict__:
                    self.__dict__['seq_length'] += next.seq_length + 2

                if 'textSelected' in self.__dict__:
                    textSelected = self.__dict__['textSelected']
                    assert self.lineStop == next.lineStart
                    textSelected[-1] += self.tagger.unicode[self.stop]
                    textSelected += next.textSelected

                if 'type_score' in self.__dict__:
                    self.type_score += self.tagger.type_score[self.stop] + self.tagger.type_score[self.stop + 1] + next.type_score

                if 'stop' in self.__dict__:
                    self.__dict__['stop'] += next.seq_length + 2

                self.lineStop = next.lineStop
                self.offsetStop = next.offsetStop
                return self

        self.__dict__['next'] = next
        if score is not None:
            if next.long_discontinuous_confidence is not None:
                score = min(score, next.long_discontinuous_confidence)
                del next.long_discontinuous_confidence
            self.long_discontinuous_confidence = score
        next.prev = self

    def __getattr__(self, index): 
        return self.__dict__.get(index, None)

    def __setattr__(self, index, rhs): 
        self.__dict__[index] = rhs

    def delete_id(self):
        if self.id:
            del self.id

    def toObject(self, type=True):
        obj = Object(seq=Object(row=self.row, col=self.col, lineStart=self.lineStart, lineStop=self.lineStop, offsetStart=self.offsetStart, offsetStop=self.offsetStop, confidence=self.confidence))
        if self.id:
            id = self.id
            obj.id = Object(
                row=id.row,
                col=id.col,
                lineStart=id.lineStart,
                lineStop=id.lineStop,
                offsetStart=id.offsetStart,
                offsetStop=id.offsetStop,
                confidence=self.confidence_id)

        if type:
            obj.type = CodonType.members[self.type].name
        return obj

    def jsonify(self):
        obj = dict(seq=dict(row=self.row, col=self.col, lineStart=self.lineStart, lineStop=self.lineStop, offsetStart=self.offsetStart, offsetStop=self.offsetStop))
        if self.id:
            id = self.id
            obj['id'] = dict(
                row=id.row,
                col=id.col,
                lineStart=id.lineStart,
                lineStop=id.lineStop,
                offsetStart=id.offsetStart,
                offsetStop=id.offsetStop)
        return obj

    def _eval_confidence(self, type=None):
        if type is None:
            type = self.type
        #self.confidence_seq is None or self.confidence_seq_next is None
        score = self.type_score[type] / self.type_score.sum()
        self.confidence = float(score * 0.2 + self.confidence_seq * 0.37 + self.confidence_seq_next * 0.37 + self.confidence_id * 0.06)

    def _eval_confidence_id(self, index):
        relation_score, relation_index = self.tagger.relation_score, self.tagger.relation_index 
        confidence_id = 0
        count = self.stop - self.start

        for i in range(self.start, self.stop):
            confidence_id += relation_score[i][std.indexOf(relation_index[i], index)]

        self.confidence_id = confidence_id / count

    def _eval_confidence_seq_prev(self, prev_score, prev_index, head=0):
        confidence_seq = 0
        count = self.stop - self.start

        for i, head in zip(range(self.start, self.stop), [head] + [-1] * (count - 1)):
            j = std.indexOf(prev_index[i], head)
            if j >= 0:
                score_j = prev_score[i][j]
                confidence_seq += score_j
                #add panelty if the prev_score is too small.
                score_j = min(max(score_j, 1e-32), 1)
                count += math.sqrt(-math.log(score_j))
            else:
                #malposition is detected: add penalty
                count += 1.5

        self.confidence_seq = confidence_seq / count

    def _eval_confidence_seq_next(self, next_indices, next=0):
        confidence_seq = 0

        count = self.stop - self.start

        for i, next in zip(range(self.start, self.stop), [1] * (count - 1) + [next]):
            if next_indices[i]:
                indices, score = [*zip(*next_indices[i])]
                j = std.indexOf(indices, next)
                if j >= 0:
                    score_j = score[j]
                    confidence_seq += score_j
                    #add panelty if the next_score is too small.
                    score_j = min(max(score_j, 1e-32), 1)
                    count += math.sqrt(-math.log(score_j))
                else:
                    #add penalty
                    confidence_seq *= 0.9
            else:
                if next:
                    #add penalty
                    count += 2
                else:
                    confidence_seq += 0.999

        self.confidence_seq_next = confidence_seq / count

    def unconfident(self, threshold):
        return self.confidence < threshold

    special_chars = ''' ;"}/>.*±,`<$-'\^!#÷~¤·{=?@&°+:§%¨×+''' #excluding []()
    illegal_nucleotide_alphebet = 'EFJLOPQXZ'
    illegal_nucleotide_chars = illegal_nucleotide_alphebet + '_' + special_chars

    def get_legal_sequences(self):
        seq_length = self.seq_length
#         assert seq_length > 1

        unicode = self.unicode
        assert len(unicode) == seq_length, f"len(unicode) = {len(unicode)}, but seq_length = {seq_length}"

        legal_sequence = [False] * (seq_length + 2)

        for i in range(seq_length):
            legal_sequence[i + 1] = is_legal_char(unicode, i)

        illegal_sequence = [None] * seq_length
        for i in range(seq_length):
            illegal_sequence[i] = not (legal_sequence[i + 1] or (legal_sequence[i] and legal_sequence[i + 2]))

        if self.type == 1:#'nucleotide':
            for i in range(seq_length):
                if unicode[i].upper() in self.illegal_nucleotide_chars:
                    illegal_sequence[i] = True
                    self.tagger.sequence_tag[i + self.start] = 0
                else:
                    break

            for i in range(seq_length - 1, -1, -1):
                if unicode[i].upper() in self.illegal_nucleotide_chars:
                    illegal_sequence[i] = True                    
                    self.tagger.sequence_tag[i + self.start] = 0
                else:
                    break

        intervals = []
        i = 0
        while i < seq_length:
            if illegal_sequence[i]:
                start = i
                while i + 1 < seq_length and illegal_sequence[i + 1]:
                    i += 1

                i += 1
                intervals.append((start, i))
            else:
                i += 1

        if not intervals:
            return

        discontinuousBlocks = []
        start = self.start
        for interval in intervals:
            _start, _stop = interval
            _start += self.start
            _stop += self.start
            discontinuousBlocks.append((start, _start))
            start = _stop
        discontinuousBlocks.append((start, self.stop))
        return discontinuousBlocks

    def sanity_check(self, tagger):
        assert self.unicode == tagger.unicode[self.start:self.stop]

    def normalize(self, tagger):
        discontinuousBlocks = self.get_legal_sequences()
        if discontinuousBlocks:
            seqs = []
            for block in discontinuousBlocks:
                start, stop = block

                while start < stop and tagger.unicode[start] == '\n':
                    start += 1

                if start == stop:
                    continue

                row, col, line, offset = tagger.coordinates(start)
                seq = Sequence(tagger, row, col, line, line + 1, offset, offset + 1, start)
                for i in range(start + 1, stop):
                    if tagger.unicode[i] != '\n':
                        seq = seq.increment()

                seqs.append(seq)

            if seqs:
                return DiscontinuousSequence(*seqs)
            return

        return self

    sizeContinuousBlock = 1

    def is_cell_single_line(self):
        return len(self.text[self.row][self.col]) == 1

    def is_single_line(self):
        return self.lineStop - self.lineStart == 1        

    def of_same_block(self, offset=1):
        ...

    def reduce_confidence(self, rate=0.0):
        self.confidence_seq = -1
        self.confidence_seq_next = -1 
        self.confidence_id = -1

    def clear_cache(self):
        for key in self.__dict__.keys() & {'type_score', 'stop', 'seq_length', 'textSelected', 'textSelectedJoined', 'seq_length_alpha', 'unicode'}:
            del self.__dict__[key]

    def unshift(self, seq):
        return DiscontinuousSequence(seq, self)

    def push(self, seq):
        return DiscontinuousSequence(self, seq)

    def update_confidence(self):
        tagger = self.tagger
        self._eval_confidence_seq_prev(tagger.prev_score, tagger.prev_index)
        self._eval_confidence_seq_next(tagger.next_indices)

    def need_adjust_start(self):
        sub_start = self.start - self.offsetStart
        sub_stop = self.start
        seq_tags = [self.tagger.sequence_tag[j] for j in range(sub_start, sub_stop)]
        if all(not tag for tag in seq_tags):
            if self.type == 1:
                return any(self.tagger.unicode[j].lower() in 'acgtu' for j in range(sub_start, sub_stop))
            else:
                return any(self.tagger.unicode[j].isalpha() for j in range(sub_start, sub_stop))

    def need_adjust_stop(self):
        sub_start = self.stop 
        sub_stop = self.stop + len(self.text[self.row][self.col][self.lineStop - 1]) - self.offsetStop
        if all(not self.tagger.sequence_tag[j] for j in range(sub_start, sub_stop)):
            if all(not LexiconTrait.is_header(self.tagger.lexicon_input[j]) for j in range(sub_start, sub_stop)):
                if self.type == 1:
                    return any(self.tagger.unicode[j].lower() in 'acgtu' for j in range(sub_start, sub_stop))
                else:
                    return any(self.tagger.unicode[j].isalpha() for j in range(sub_start, sub_stop))

    #adjust the start to the start of the cell
    def adjust_start(self, offset=None):
        if offset is None:
            offset = self.offsetStart

        if self.offsetStart < offset:
            return self

        self.start -= offset
        self.offsetStart -= offset
        self.clear_cache()
        long_discontinuous_confidence = self.long_discontinuous_confidence
        next = self.next
        newSeq = self.normalize(self.tagger)
        if newSeq is not self:
            newSeq.update_confidence()

        newSeq.long_discontinuous_confidence = long_discontinuous_confidence
        if next:
            newSeq.set_next(next)
        return newSeq

    #adjust the stop to remove the unwanted tailing characters
    def adjust_stop(self, offset=None):
        max_offsetStop = len(self.text[self.row][self.col][self.lineStop - 1])
        if offset is None:
            offset = max_offsetStop - self.offsetStop

        if self.offsetStop + offset > max_offsetStop:
            return self

        self.offsetStop += offset
        self.clear_cache()
        long_discontinuous_confidence = self.long_discontinuous_confidence
        next = self.next
        newSeq = self.normalize(self.tagger)
        if newSeq is not self:
            newSeq.update_confidence()

        newSeq.long_discontinuous_confidence = long_discontinuous_confidence
        if next:
            newSeq.set_next(next)
        return newSeq

    @property
    def tail_textContent(self):
        max_offsetStop = len(self.text[self.row][self.col][self.lineStop - 1])
        return self.text[self.row][self.col][self.lineStop - 1][self.offsetStop:max_offsetStop]

    def isupper(self):
        return all(ch.isupper() or ch.isspace() for ch in str(self))

    def islower(self):
        return all(ch.islower() or ch.isspace() for ch in str(self))

    def adjust_block(self):
        ...

    def get_head(self):
        header = self.text[self.row][self.col][self.lineStart][:self.offsetStart]
        if self.type == 1 and re.search("5[′']\s*-?\s*?$", header):
            return "5'-"

    def get_tail(self):
        tail = self.text[self.row][self.col][self.lineStop - 1][self.offsetStop:]
        if self.type == 1 and re.match("\s*-?\s*?3[′']", tail):
            return "-3'"

    def startswith(self, header):
        return self.get_head() == header and not self.get_tail()

    def endswith(self, tail):
        return self.get_tail() == tail and not self.get_head()

class DiscontinuousSequence:

    is_Sequence = False

    @staticmethod
    def yield_from_seq(seq):
        for s in seq:
            if s.is_Sequence:
                yield s
            else:
                yield from s.seq

    def __new__(cls, *seqs, long_discontinuous_confidence=None):
        seq = [*cls.yield_from_seq(seqs)]
        if len(seq) == 1:
            return seq[0]

        self = object.__new__(cls)
        self.seq = seq

        if long_discontinuous_confidence is not None:
            self.long_discontinuous_confidence = long_discontinuous_confidence
        return self 

    def __str__(self):
        return '\t'.join((str(seq) for seq in self.seq))

    __repr__ = __str__

    def increment(self):
        last = self.seq[-1].increment()
        if last is not self.seq[-1]:
            self.seq = self.seq[:-1] + last.seq

        return self

    @computed
    def textSelected(self):
        return [seq.textSelected for seq in self.seq]

    @computed
    def textSelectedJoined(self):
        return '\t'.join([seq.textSelectedJoined for seq in self.seq])

    @property
    def idText(self):
        return self.seq[-1].idText

    @computed
    def type(self):
        type = sum(seq.type_score for seq in self.seq).argmax()
        return 2 if not type else type

    def jsonify(self):
        seq = [seq.jsonify() for seq in self.seq]
        root = seq[0]
        last = seq[0]

        for i in range(1, len(seq)):
            s = seq[i]
            last['next'] = s
            last = s
        return root

    def toObject(self):
        seq = [seq.toObject(type=None) for seq in self.seq]
        root = seq[0]
        last = seq[0]

        for i in range(1, len(seq)):
            s = seq[i]
            last.next = s
            last = s

        root.type = CodonType.members[self.type].name
        return root

    @computed
    def stop(self):
        return self.seq[-1].stop

    @computed
    def start(self):
        return self.seq[0].start

    def compareTo(self, i):
        if self.stop <= i:
            return -1
        if self.start > i:
            return 1
        return 0

    def compareToRange(self, ranges):
        start, stop = ranges

        if self.stop <= start:
            return -1
        if self.start >= stop:
            return 1
        return 0

    def decode_relation_ptr(self):
        id_start_vote = defaultdict(int)
        count = 0
        for s in self.seq:
            count += s._decode_relation_ptr(id_start_vote)

        for key in id_start_vote:
            id_start_vote[key] /= math.sqrt(count)

        return id_start_vote

    @computed
    def seq_length(self):
        return sum(seq.seq_length for seq in self.seq)

    @computed
    def seq_length_alpha(self):
        return sum(seq.seq_length_alpha for seq in self.seq)

    @computed
    def sizeContinuousBlock(self):
        return len(self.seq)

    def delete_id(self):
        self.seq[-1].delete_id()

    @property
    def id(self):
        return self.seq[-1].id

    def insert_id(self, *args):
        return self.seq[-1].insert_id(*args)

    def __getattr__(self, index): 
        return self.__dict__.get(index, None)

    def __setattr__(self, index, rhs): 
        self.__dict__[index] = rhs

    def __delattr__(self, attr):
        del self.__dict__[attr]

    def _eval_confidence(self):
        for seq in self.seq:
            seq._eval_confidence(type=self.type)

    def _eval_confidence_seq_prev(self, *args):
        head = self.seq[0].start
        for seq in self.seq:
            seq._eval_confidence_seq_prev(*args, head=head - seq.start)
            head = seq.stop - 1

    def _eval_confidence_seq_next(self, next_indices):
        next = self.seq[-1].stop
        for seq in reversed(self.seq):
            seq._eval_confidence_seq_next(next_indices, next=next - seq.stop)
            next = seq.start + 1

    @computed
    def confidence_id(self):
        s = 0
        seq_length = 0
        for seq in self.seq:
            s += seq.confidence_id * self.seq_length
            seq_length += self.seq_length
        return s / seq_length

    def _eval_confidence_id(self, *args):
        for seq in self.seq:
            seq._eval_confidence_id(*args)

    def unconfident(self, threshold):
        for seq in self.seq:
            if seq.unconfident(threshold):
                return True

        if self.long_discontinuous_confidence is not None:
            return self.long_discontinuous_confidence < threshold

    def normalize(self, tagger):
        hit = False
        seqs = []
        for seq in self.seq:
            _seq = seq.normalize(tagger)
            if _seq is None:
                hit = True
                continue

            if _seq is not seq:
                hit = True

            seqs.append(_seq)

        if hit:
            if seqs:
                return DiscontinuousSequence(*seqs)
            return
        return self

    def sanity_check(self, tagger):
        for seq in self.seq:
            seq.sanity_check(tagger)

    def is_single_line(self):
        ...

    def of_same_block(self, offset=1):
        if len({seq.col for seq in self.seq}) > 1:
            return False

        for seq in self.seq:
            if seq.offsetStart:
                return False

        rows = [seq.row for seq in self.seq]
        return [*range(rows[0], rows[-1] + offset, offset)] == rows

    def are_single_lines(self):
        for seq in self.seq:
            if not seq.is_single_line:
                return

        if len({seq.lineStart for seq in self.seq}) == 1 and len({seq.row for seq in self.seq}) == 1:
            cols = [seq.col for seq in self.seq]
            diff = {cols[i] - cols[i - 1] for i in range(1, len(cols))}
            if len(diff) == 1:
                [diff] = diff
                return diff == 1

    def reduce_confidence(self, rate=0.0):
        for seq in self.seq:
            seq.reduce_confidence(rate)

    @property
    def row(self):
        return self.seq[0].row

    @property
    def col(self):
        return self.seq[0].col

    @property
    def rowStart(self):
        return self.seq[0].row

    @property
    def rowStop(self):
        return self.seq[-1].row + 1

    @property
    def next(self):
        return self.seq[-1].next

    def set_next(self, next, score=None):
        self.seq[-1].set_next(next)
        if score is not None:
            if next.long_discontinuous_confidence is not None:
                score = min(score, next.long_discontinuous_confidence)
                del next.long_discontinuous_confidence

            self.long_discontinuous_confidence = score

    def is_illegal_seq_id(self, id_start):
        tagger = self.tagger
        id_row, id_col = tagger.physical_index_inputs[id_start][:2]

        rowStart = self.rowStart #str(self).startswith('DNAKNSLYLQMNSLRAED')
        rowStop = self.rowStop
        col = {s.col for s in self.seq}
        if len(col) == 1:
            [col] = col
            if id_row < rowStart:
                for row in range(id_row, rowStart):
                    if any(tagger.sequence_tag[j] for j in range(*tagger.interval_by_cell_coordinates(row, col))):
                        return True

            elif id_row >= rowStop:
                for row in range(rowStop, id_row + 1):
                    if any(tagger.sequence_tag[j] for j in range(*tagger.interval_by_cell_coordinates(row, col))):
                        return True

                    if id_col > col:
                        start, stop = tagger.interval_by_cell_ranges(row, col, id_col)
                        arr = tagger.seq_id_pairs_from_interval(start, stop)
                        if arr and arr[-1][0] == 'digit':
                            return True
                    elif id_col < col:
                        start, stop = tagger.interval_by_cell_ranges(row, id_col + 1, col + 1)
                        arr = tagger.seq_id_pairs_from_interval(start, stop)
                        if arr and arr[0][0] == 'header':
                            return True


            else:
                if id_col > col:
                    for col in range(col + 1, id_col):
                        if any(LexiconTrait.is_header(tagger.lexicon_input[j]) for j in range(*tagger.interval_by_cell_coordinates(id_row, col))):
                            return True
                elif id_col < col:
                    ...
                else:
                    ...

    def unshift(self, seq):
        if seq.is_Sequence:
            self.seq.insert(0, seq)
        else:
            self.seq = seq.seq + self.seq

        return self

    def push(self, seq):
        if seq.is_Sequence:
            self.seq.append(seq)
        else:
            self.seq += seq.seq

        return self

    def update_confidence(self):
        tagger = self.tagger
        self._eval_confidence_seq_prev(tagger.prev_score, tagger.prev_index)
        self._eval_confidence_seq_next(tagger.next_indices)

    def need_adjust_start(self):
        return self.seq[0].need_adjust_start()

    def need_adjust_stop(self):
        last = self.seq[-1]
        next = last.next
        if next:
            last = next

        return last.need_adjust_stop()

    #adjust the start to the start of the cell
    def adjust_start(self, offset=None):
        newSeq = self.seq[0].adjust_start(offset)
        if newSeq.is_Sequence:
            self.seq[0] = newSeq
        else:
            self.seq = newSeq.seq + self.seq[1:]
        return self

    #adjust the start to the start of the cell
    def adjust_stop(self, offset=None):
        last = self.seq[-1]
        if last.next:
            last = last.next
            next = True
        else:
            next = False

        newSeq = last.adjust_stop(offset)
        if next:
            self.seq[-1].next = newSeq
        elif newSeq.is_Sequence:
            self.seq[-1] = newSeq
        else:
            self.seq = self.seq[:-1] + newSeq.seq

        return self

    def clear_cache(self):
        for key in self.__dict__.keys() & {'type', 'type_score', 'stop', 'seq_length', 'textSelected', 'textSelectedJoined', 'seq_length_alpha', 'sizeContinuousBlock', 'confidence_id'}:
            del self.__dict__[key]

    def isupper(self):
        return all(seq.isupper() for seq in self.seq)

    def islower(self):
        return all(seq.islower() for seq in self.seq)

    def adjust_block(self):
        hit = False
        if self.of_same_block(offset=2):
            row = self.rowStop + 1
            col = self.col
            tagger = self.tagger
            if not tagger.is_blank_cell(row, col):
                start, stop = tagger.interval_by_cell_coordinates(row, col)
                if all(not tagger.sequence_tag[i] and not tagger.lexicon_input[i] for i in range(start, stop)):
                    if all(ch in 'ACGT' for ch in tagger.unicode[start:stop]) and self.isupper() and self.type == 1 or \
                    all(ch.isupper() for ch in tagger.unicode[start:stop]) and self.isupper() and self.type == 2:
                        hit = True

        elif self.of_same_block(offset=1):
            row = self.rowStop
            col = self.col
            tagger = self.tagger
            if not tagger.is_blank_cell(row, col):
                start, stop = tagger.interval_by_cell_coordinates(row, col)
                if all(not tagger.sequence_tag[i] and not tagger.lexicon_input[i] for i in range(start, stop)):
                    if all(ch in 'ACGT' for ch in tagger.unicode[start:stop]) and self.isupper() and self.type == 1 or \
                    all(ch.isupper() for ch in tagger.unicode[start:stop]) and self.isupper() and self.type == 2:
                        hit = True

        if hit:
            id = self.id
            if id:
                del self.seq[-1].id

            self.seq.append(Sequence(tagger, row, col, 0, 1, 0, stop - start, start))

            if id:
                self.seq[-1].id = id
                self.seq[-1]._eval_confidence_id(tagger.digit_indices.index(tagger.indexOf(id.row, id.col, id.lineStart, id.offsetStart)))
            else:
                self.seq[-1]._eval_confidence_id(-1)
            self.seq[-1].update_confidence()


    @property
    def tagger(self):
        return self.seq[0].tagger

    def get_head(self):
        return self.seq[0].get_head()

    def startswith(self, header):
        return self.get_head() == header and not self.get_tail()

    def get_tail(self):
        return self.seq[-1].get_tail()

    def endswith(self, tail):
        return self.get_tail() == tail and not self.get_head()


def criteria(interval, offset):
    start, stop, *_ = interval
    if start > offset:
        return 1

    if stop <= offset:
        return -1

    return 0


class AhocorasickTagger:
    labels = ('header', 'phrase', 'triple', 'codon', 'field', 'number')

    def __init__(self, text, textContent=None):
        self.text = text
        if textContent is None:
            textContent = '\v'.join(['\t'.join(['\n'.join(td) for td in tr]) for tr in text])

        textContent = re.sub('\u2003|\u00a0', ' ', textContent)
        self.textContent = textContent.lower()

        self.ner_result = lib.ahocorasick_ner_en(self.textContent)

    @property
    def segments(self):
        return [(self.textContent[begin:end], self.labels[index]) for begin, end, index in self.ner_result]

    def strip(self, offsetStart, offsetStop):
        while offsetStart < offsetStop and self.textContent[offsetStop - 1] in " _":
            offsetStop -= 1

        while offsetStart < offsetStop and self.textContent[offsetStart] in " _":
            offsetStart += 1

        return offsetStart, offsetStop

    tolerants = "+-'156/*?()"

    def dna_detect(self, minLength=7, usePhraseCount=True):
        offsetStart = 0

        self.phraseCount = 0

        def generator():
            for start, stop, _ in self.ner_result:
                yield (start, stop)

            yield (len(self.textContent), 0)

        offsets = []        
        for i, (start, stop) in enumerate(generator()):
            offsetStop = start

            if offsetStart < offsetStop: 
                offsetStart, offsetStop = self.strip(offsetStart, offsetStop)                    
                if offsetStop - offsetStart >= minLength:

                    if not offsets and offsetStart >= 2:
                        start = offsetStart - 1
                        if self.textContent[start] in self.tolerants: 
                            while self.textContent[start - 1].isalpha():
                                start -= 1
                                if not start:
                                    break

                            if start <= offsetStart - 2:
                                offsetStart = start

                    if i < len(self.ner_result) and self.labels[self.ner_result[i][-1]] == 'phrase':
                        self.phraseCount += 1
                        if usePhraseCount and self.phraseCount >= 2:
                            return

                    offsets.append([offsetStart, offsetStop])
                else:
                    if i < len(self.ner_result) and self.labels[self.ner_result[i][-1]] == 'phrase':
                        self.phraseCount += 1
                        if usePhraseCount and self.phraseCount >= 2:
                            return

                    if offsets:
                        _stop = offsets[-1][1]
                        if _stop + 1 == offsetStart and self.textContent[_stop] in self.tolerants:
                            if _stop + 1 < len(self.textContent) and self.textContent[_stop + 1].isalpha():
                                offsets[-1][1] = offsetStop
            else:
                if i < len(self.ner_result) and self.labels[self.ner_result[i][-1]] == 'phrase':
                    self.phraseCount += 1
                    if usePhraseCount and self.phraseCount >= 2:
                        return

            offsetStart = stop

        if offsets:
            for i in range(1, len(offsets)):
                offsetStart, offsetStop = offsets[i - 1]
                _offsetStart, _offsetStop = offsets[i]
                if offsetStop - offsetStart >= 7 and _offsetStop - _offsetStart >= 7:
                    gap = self.textContent[offsetStop:_offsetStart]
                    if len(gap) == 1 or len(gap) <= 5 and ',' in gap and re.search('^[\[|]|[\]|]$', gap):
                        offsets[i - 1][1] = _offsetStop
                        offsets[i][0] = offsetStart

            self.entityOffset = max(offsets, key=lambda args: args[1] - args[0])        
            return self.entityOffset

    def detect_parallel(self, row, col, k, minLength=7):
        offsetStart = 0

        def generator():
            for start, stop, _ in self.ner_result:
                yield (start, stop)

            yield (len(self.textContent), 0)

        offsets = []        
        for i, (offsetStop, _offsetStart) in enumerate(generator()):

            if offsetStart < offsetStop: 
                offsetStart, offsetStop = self.strip(offsetStart, offsetStop)                    
                if offsetStop - offsetStart >= minLength:
                    for m in re.finditer('\w+', self.text[offsetStart:offsetStop]):
                        start, end = m.start(), m.end()
                        if end - start >= minLength:
                            offsets.append([start + offsetStart, end + offsetStart])

            offsetStart = _offsetStart

        if offsets:
            seqs = []
            offsetStop = 0
            for i, (offsetStart, _offsetStop) in enumerate(offsets): 
                spaceCountBefore = offsetStart - offsetStop

                offsetStop = _offsetStop
                length = offsetStop - offsetStart

                start = offsets[i + 1][0] if i + 1 < len(offsets) else len(self.text) 
                spaceCountAfter = start - offsetStop

                confidence = length / (length + spaceCountBefore + spaceCountAfter)

                seqs.append(Object(
                    row=row,
                    col=col,
                    lineStart=k,
                    lineStop=k + 1,
                    offsetStart=offsetStart,
                    offsetStop=offsetStop,
                    confidence=confidence * 0.95))

            return seqs

    def match_number_after_header(self, reverse=False):
        if reverse:
            for i in range(len(self.ner_result) - 1, -1, -1):
                _, end, index = self.ner_result[i]
                if self.labels[index] == 'header':
                    i += 1
                    break
            else:
                return
        else:
            for i, (_, end, index) in enumerate(self.ner_result):
                if self.labels[index] == 'header':
                    i += 1
                    break
            else:
                return

        if i < len(self.ner_result):
            _start, _end, index = self.ner_result[i]
            gap = self.textContent[end: _start]
            if not gap.strip():
                result = self.match_number(i)
                if result:
                    result.header = self.ner_result[i - 1][:2]
                return result

    def header(self):
        for offsetStart, offsetStop, index in self.ner_result:
            if self.labels[index] == 'header':
                return [offsetStart, offsetStop]

    def extract(self, label):
        arr = []
        for offsetStart, offsetStop, index in self.ner_result:
            if self.labels[index] == label:
                arr.append(Object(offsetStart=offsetStart, offsetStop=offsetStop))
        return arr

    def extract_all(self):
        vocab = [[], [], [], [], [], []]
        for offsetStart, offsetStop, index in self.ner_result:
            vocab[index].append(Object(offsetStart=offsetStart, offsetStop=offsetStop))

        return vocab

    def confidence(self):
        offsetStart = 0

        def generator():
            for start, stop, index in self.ner_result:
                yield (start, stop, self.labels[index])

            yield (len(self.textContent), 0, '')

        usefulLength = 0     
        self.phraseCount = 0
        for start, stop, label in generator():
            if label == 'phrase':
                self.phraseCount += 1
            offsetStop = start

            if offsetStart < offsetStop: 
                offsetStart, offsetStop = self.strip(offsetStart, offsetStop)
                usefulLength += offsetStop - offsetStart

            offsetStart = stop
        if self.phraseCount:
            return usefulLength / sum([len(text) for text in self.text])
        return 1

    @computed
    def seq_length(self):
        start, stop, *_ = self.stopsAbsolute[-1]
        return stop

    @computed
    def stopsExtended(self):
        '''
        cached_property of stops
        returning the [start, stop] indices 
        '''
        stops = []
        sgm = 0
        for tr in self.text:
            for td in tr:
                for sent in td:
                    start = sgm
                    stop = start + len(sent) + 1
                    stops.append((start, stop))
                    sgm = stop
        return stops

    def translate(self, offset):
        index = std.binary_search(self.stopsExtended, offset, criteria)
        start, _, offsetStart, *_ = self.stopsExtended[index]
        return offset - start + offsetStart

    @computed
    def stopsAbsolute(self):
        '''
        cached_property of stops
        returning the [start, stop] indices 
        '''
        stops = []
        start = 0
        for row, tr in enumerate(self.text):
            for col, td in enumerate(tr):
                for line, sent in enumerate(td):
                    stop = start + len(sent) + 1
                    stops.append((start, stop, line, col, row))
                    start = stop

        assert start == len(self.textContent) + 1
        return stops

    @computed
    def lengths(self):
        offsetStartss = []
        offset = 0

        for tr in self.text:
            offsetStarts = []
            for td in tr:
                offsetStart = []
                for sent in td:
                    offsetStart.append(offset)
                    offset += len(sent) + 1
                offsetStarts.append(offsetStart)
            offsetStartss.append(offsetStarts)

        return offsetStartss

    def indexOf(self, row, col, line, offset):
        return self.lengths[row][col][line] + offset

    def coordinates(self, pos):
        # the inverse function of indexOf
        index = std.binary_search(self.stopsAbsolute, pos, criteria)
        start, stop, line, col, row = self.stopsAbsolute[index]

        offset = pos - start
        assert offset >= 0

        assert offset <= len(self.text[row][col][line])
        return row, col, line, offset


#reference https://www.regular-expressions.info/unicode.html
@unique
class CType(Enum):
    Zs = () #0, a whitespace character that is invisible, but does take up space.
    Zp = () #1,
    Zl = () #2,
    So = () #3,
    Sm = () #4,
    Sk = () #5,
    Sc = () #6,
    Ps = () #7,
    Po = () #8,
    Pi = () #9,
    Pf = () #10,
    Pe = () #11,
    Pd = () #12, any kind of hyphen or dash. '-'
    Pc = () #13, a punctuation character such as an underscore that connects words. '_'
    No = () #14,
    Nl = () #15,
    Nd = () #16, a digit zero through nine in any script except ideographic scripts. [0-9]
    Mn = () #17,
    Me = () #18,
    Mc = () #19,
    Lu = () #20, an uppercase letter that has a lowercase variant. [A-Z]
    Lt = () #21,
    Lo = () #22,
    Lm = () #23,
    Ll = () #24, a lowercase letter that has an uppercase variant. [a-z]
    Cs = () #25,
    Co = () #26,
    Cn = () #27,
    Cf = () #28,
    Cc = () #29, an ASCII or Latin-1 control character: 0x00–0x1F and 0x7F–0x9F. eg: \t\n\v

    def __new__(cls):
        value = len(cls.__members__)
        obj = object.__new__(cls)
        obj._value_ = value
        return obj



CType.members = [*CType.__members__.values()]


@unique
class LexiconTrait(Enum):
    null = ()  # 0
    phrase_beg = ()  # 1
    phrase_mid = ()  # 2
    phrase_end = ()  # 3

    header_beg = ()  # 4
    header_mid = ()  # 5
    header_end = ()  # 6    

    triple_space = ()  # 7
    triple_beg = ()  # 8
    triple_mid = ()  # 9
    triple_end = ()  # 10

    codon_beg = ()  # 11
    codon_mid = ()  # 12
    codon_end = ()  # 13

    field_beg = ()  # 14
    field_mid = ()  # 15
    field_end = ()  # 16

    number_beg = ()  # 17
    number_mid = ()  # 18
    number_end = ()  # 19

    def __new__(cls):
        value = len(cls.__members__)
        obj = object.__new__(cls)
        obj._value_ = value
        return obj

    @property
    def tagName(self):
        return self.name.split('_')[0]

    @classmethod
    def tagNameOf(cls, tag):
        return cls.members[tag].tagName

    @classmethod
    def is_header_or_phrase(cls, tag):
        return tag > 0 and tag < 7

    @classmethod
    def is_header(cls, tag):
        return tag >= 4 and tag < 7

    @classmethod
    def ne_header_or_phrase(cls, tag):
        return tag == 0 or tag >= 7

    @classmethod
    def is_triple(cls, tag):
        return tag >= 7 and tag < 11

    @classmethod
    def is_begin(cls, tag):
        return tag in (1, 4, 8, 11, 14, 17)

    @classmethod
    def is_column(cls, tag):
        return tag >= 11 and tag < 20

    @classmethod
    def is_codon_column(cls, tag):
        return tag >= 11 and tag < 14

    @classmethod
    def is_field_column(cls, tag):
        return tag >= 14 and tag < 17

    @classmethod
    def is_number_column(cls, tag):
        return tag >= 17 and tag < 20

    @classmethod
    def column_type(cls, tag):
        if cls.is_header(tag):
            return 1

        if cls.is_codon_column(tag):
            return 2

        if cls.is_field_column(tag):
            return 3

        if cls.is_number_column(tag):
            return 4

        return 5 #unknown column type

LexiconTrait.members = [*LexiconTrait.__members__.values()]


@unique
class SequenceTag(Enum):
    null = ()  # 0

    sequence_beg = ()  # 1
    sequence_mid = ()  # 2
    sequence_end = ()  # 3

    def __new__(cls):
        value = len(cls.__members__)
        obj = object.__new__(cls)
        obj._value_ = value
        return obj

    @classmethod
    def getattr(cls, typename, pos):
        return getattr(cls, typename + '_' + pos)

    @property
    def tagName(self):
        return self.name.split('_')[0]

    @classmethod
    def is_beg(cls, value):
        return value == cls.sequence_beg.value
#         return value in (cls.nucleotide_beg.value, cls.polypeptide_beg.value, cls.amino_acid_beg.value)

    @classmethod
    def is_mid(cls, value):
        return value == cls.sequence_mid.value
#         return value in (cls.nucleotide_mid.value, cls.polypeptide_mid.value, cls.amino_acid_mid.value)

    @classmethod
    def is_end(cls, value):
        return value == cls.sequence_end.value
#         return value in (cls.nucleotide_end.value, cls.polypeptide_end.value, cls.amino_acid_end.value)

    @classmethod
    def is_end_or_null(cls, value):
        return value == cls.sequence_end.value or value == cls.null.value
#         return value in (cls.nucleotide_end.value, cls.polypeptide_end.value, cls.amino_acid_end.value, cls.null.value)

    @classmethod
    def typename(cls, value):
        return cls.members[value].tagName

SequenceTag.members = [*SequenceTag.__members__.values()]

@unique
class CodonType(Enum):
    null = ()  # 0

    nucleotide = ()  # 1

    singleAA = ()  # 2

    trigraphAA = ()  # 3

    def __new__(cls):
        value = len(cls.__members__)
        obj = object.__new__(cls)
        obj._value_ = value
        return obj

CodonType.members = [*CodonType.__members__.values()]


class SymmetricBoundAnalysis:

    lower_bound = -80

    def __init__(self):
        self.lower = []
        self.min = 0

    def add_lower_bound(self, lower):
        self.lower.append(lower)
        if lower < self.min:
            self.min = lower

    def lower_bound_coverage(self):
        length = len(self.lower)
        if not length:
            return 1
        return sum(int(value > self.lower_bound) for value in self.lower) / length

SymmetricBoundAnalysis = SymmetricBoundAnalysis()

#in all, there are 64 different style tag combinations
StyleTag = {}
StyleTag['b'] = StyleTag['bold'] = 2 ** 0
StyleTag['i'] = StyleTag['italic'] = 2 ** 1
StyleTag['u'] = StyleTag['uline'] = 2 ** 2
StyleTag['highlight'] = StyleTag['footnote'] = StyleTag['number'] = 2 ** 3
StyleTag['sup'] = StyleTag['super'] = StyleTag['superscript'] = 2 ** 4
StyleTag['sub'] = StyleTag['subscript'] = 2 ** 5


class LogicalCell:

    def __init__(self, row, col, rowspan, colspan, physical_row, physical_col):
        self.row = row
        self.col = col
        self.physical_row = physical_row
        self.physical_col = physical_col
        self.rowspan = rowspan
        self.colspan = colspan
        self.text = []

    def shift(self, colspan=1):
        self.col += colspan

    @computed           
    def width(self):
        return max(len(chars) for chars in self.text)

    def __str__(self):
        s = []
        for chars in self.text:
            for char in chars:
                s.append(char['char'])
        return ''.join(s)

    __repr__ = __str__

    @classmethod
    def col_width(cls, logicalText, colStart, colStop):
        max_width = 0
        for row in range(len(logicalText)):

            width = 0
            for cell in logicalText[row][colStart:colStop]:
                if cell:
                    width += cell.width

            if width > max_width:
                max_width = width

        return max_width

class BatchAhocorasickTagger:

    debug = debug
    check_singleAA = False

    def __init__(self, text, rowspan={}, colspan={}, align={}, valign={}, style={}, thead={}, codon=None, pn=None):
        self.pn = pn
        if isinstance(text, str):
            text = [[td.split('\n') for td in tr.split('\t')] for tr in text.split('\v')]

        if isinstance(rowspan, str):
            rowspan = json.loads(rowspan)

        if isinstance(colspan, str):
            colspan = json.loads(colspan)

        if isinstance(align, str):
            align = json.loads(align)

        if isinstance(valign, str):
            valign = json.loads(valign)

        if isinstance(style, str):
            style = json.loads(style)

        if isinstance(thead, str):
            thead = json.loads(thead)

        if isinstance(codon, str):
            codon = json.loads(codon)

        self.text = text
        self.rowspan = std.json_to_array(rowspan)
        self.colspan = std.json_to_array(colspan)
        self.align = std.json_to_array(align)
        self.valign = std.json_to_array(valign)
        self.style = std.json_to_array(style)
        self.thead = std.json_to_array(thead)
        self.codon = codon

    def rows_in_column_header(self, hasNext):
        rows = set()
        for row, tr in enumerate(self.thead):
            if tr is None:
                continue

            for cellType in tr:
                if cellType == 'head' and len(tr) > 1:
                    if row < len(self.text):
                        rows.add(row)
                    break

        for pos, tag in enumerate(self.lexicon_input):
            if LexiconTrait.is_column(tag):
                rows.add(self.index_inputs[pos][0])

        rowsFromSeqID = set()
        for row in rows:
            if row in hasNext:
                rowsFromSeqID.add(row + 1)
            if row - 1 in hasNext:
                rowsFromSeqID.add(row - 1)

        return rows | rowsFromSeqID

    def rows_in_seq_id_header(self, hasNext):
        rows = set()
        import numpy as np
        lexicon_input = np.array(self.lexicon_input)
        prev_lexicon_input = np.concat([np.zeros((1,), dtype=np.int32), lexicon_input[:-1]])
        is_header_without_beg = (lexicon_input == LexiconTrait.header_mid.value) & (prev_lexicon_input != LexiconTrait.header_mid.value) & (prev_lexicon_input != LexiconTrait.header_beg.value)
        for i, tag in enumerate(lexicon_input):
            if LexiconTrait.is_header(tag):
                row, col, *_ = self.coordinates(i)
                logical_row, logical_col = self.logical_indices(row, col)
                if self.is_header_without_id[logical_row + 1][logical_col + 1]:
                    rows.add(row)
                    if is_header_without_beg[i]:
                        rows.add(row - 1)
                        hasNext.add(row - 1)
        return rows

    def scan_for_header(self):
        hasNext = set()
        rows = self.rows_in_seq_id_header(hasNext) | self.rows_in_column_header(hasNext)
        rows = [*rows]
        rows.sort()

        text = []
        rowspan = []
        colspan = []
        align = []
        valign = []
        style = []
        for row in rows:
            text.append(self.text[row])
            rowspan.append(self.rowspan[row] if row < len(self.rowspan) else [])
            colspan.append(self.colspan[row] if row < len(self.colspan) else [])
            align.append(self.align[row] if row < len(self.align) else [])
            valign.append(self.valign[row] if row < len(self.valign) else [])
            style.append(self.style[row] if row < len(self.style) else [])

        thead = []
        for row in range(len(rows)):
            for col in range(len(text[row])):
                std.setitem(thead, row, col, 'head')

        return text, rowspan, colspan, align, valign, style, thead

    def swap_char(self, pos):
        row, col, line, offset = self.coordinates(pos)
        [*text] = self.text[row][col][line]

        text[offset] = random.choices(Sequence.special_chars, k=1)[0]
        self.text[row][col][line] = ''.join(text)


    def delete_char(self, seq, pos):
        row, col, line, offset = self.coordinates(pos)
        [*text] = self.text[row][col][line]

        del text[offset]
        self.text[row][col][line] = ''.join(text)

        if line == seq['lineStop'] - 1:
            seq['offsetStop'] -= 1

        if self.style:
            row = str(row)
            col = str(col)
            line = str(line)
            style = self.style
            if row in style:
                style = style[row]
                if col in style:
                    style = style[col]
                    if line in style:
                        style = style[line]
                        for tag, domain in style.items():
                            domain = (Union if 'args' in domain else Range)(**domain)
                            if offset in domain:
                                domain -= Range(offset, offset + 1)
                                style[tag] = domain.dict


    def augment_last(self, last, type):
        hit = False
        seq = last['seq']

        start, stop = self.seq_to_range(seq)
        prob = random.random()

        if type == 'trigraphAA':
            if prob < 0.1:
                if stop - start > 15:
                    #ready to be improved
                    return
                    pos = random.randrange(start + 1, stop - 1)
                    if self.lexicon_input[pos] == LexiconTrait.triple_space.value:
                        self.swap_char(pos)
                        hit = True

        else:
            if prob < 0.25:
                if stop - start > 28:
                    pos = random.randrange(start + 13, stop - 15)
                    if self.unicode[pos - 4:pos + 7].isalpha():
                        row, col, line, offset = self.coordinates(pos)
                        [*text] = self.text[row][col][line]
                        text[offset:offset + 3] = random.choices(Sequence.special_chars, k=3)
                        self.text[row][col][line] = ''.join(text)

                        lineStop = seq['lineStop']
                        seq['lineStop'] = line + 1

                        offsetStop = seq['offsetStop']
                        seq['offsetStop'] = offset

                        next = dict(seq=dict(row=row, col=col, lineStart=line, lineStop=lineStop, offsetStart=offset + 3, offsetStop=offsetStop))

                        id = last.get('id')
                        if id:
                            next['id'] = id
                            del last['id']

                        if 'next' in last:
                            next['next'] = last['next']

                        last['next'] = next
                        hit = True

            elif prob < 0.5:
                if stop - start > 10:
                    pos = random.randrange(start + 1, stop - 1)
                    if self.unicode[pos] != '\n' and self.unicode[pos - 1].isalpha() and self.unicode[pos + 1].isalpha():
                        if self.unicode[pos] in '()[]':
                            return

                        self.swap_char(pos)
                        hit = True

        return hit

    def lasts(self, last):
        lasts = []
        while True:
            lasts.append(last)

            if 'next' in last:
                last = last['next']
            else:
                break

        return lasts

    def clear_cache(self):
        for key in self.__dict__.keys() - {'text', 'rowspan', 'colspan', 'align', 'valign', 'style', 'thead', 'codon', 'pn'}:
            del self.__dict__[key]

    def detect_suitable_rows(self):
        index2row = []
        for i, head in enumerate(self.codon):
            rows = set()
            last = head
            row_id = -1
            while True:
                rows.add(last['seq']['row'])

                if 'id' in last: 
                    row_id = last['id']['row']

                if 'next' in last:
                    last = last['next']
                else:
                    break

            rowStart = min(rows)
            rowStop = max(rows) + 1

            for row in range(rowStart, rowStop):
                if row < len(self.rowspan):
                    rowspan = self.rowspan[row]
                    if not rowspan:
                        continue

                    for span in rowspan:
                        if not span:
                            continue

                        rows |= {*range(row, row + span)}

            #consider rowspan from previous left cells
            index2row.append((i, rows, row_id))

        shuffle(index2row)
#         print([i for i, *args in index2row])
        return index2row

    def delete_codon_at(self, codon, row):
        last = codon
        while True:
            if 'next' in last:
                if last['seq']['row'] < row and last['next']['seq']['row'] == row:

                    while last['next']['seq']['row'] == row:
                        if 'next' in last['next']:
                            last['next'] = last['next']['next']
                        else:
                            if 'id' in last['next']:
                                last['id'] = last['next']['id']

                            del last['next']
                            break
                    break

                last = last['next']
            else:
                break            

    def modify_continuous_codon(self, codon):
        seq = codon['seq']
        row = seq['row']
        col = seq['col']

        lineStart = seq['lineStart']
        lineStop = seq['lineStop']

        if lineStop - lineStart == 1:
            return

        line = random.randrange(lineStart, lineStop)

        if line == lineStop - 1:
            seq['offsetStop'] = len(self.text[row][col][line - 1])

        del self.text[row][col][line]

        seq['lineStop'] -= 1
        if row < len(self.style):
            if col < len(self.style[row]):
                if line < len(self.style[row][col]):
                    del self.style[row][col][line]

        self.clear_cache()


    def shift_codon(self, interval):
        del self.text[interval.start:interval.stop]

        codon = self.codon

        for last in codon:
            while True:
                seq = last['seq']

                if seq['row'] >= interval.stop:
                    seq['row'] -= interval.card

                if 'id' in last:
                    id = last['id']
                    if id['row'] >= interval.stop:
                        id['row'] -= interval.card

                if 'next' in last:
                    last = last['next']
                else:
                    break

        interval = [*range(interval.stop - 1, interval.start - 1, -1)]

        for row in interval:
            if row < len(self.rowspan):
                del self.rowspan[row]

            if row < len(self.colspan):
                del self.colspan[row]

            if row < len(self.align):
                del self.align[row]

            if row < len(self.valign):
                del self.valign[row]

            if row < len(self.style):
                del self.style[row]

            if row < len(self.thead):
                del self.thead[row]

        self.clear_cache()

    def try_deleting(self):
        funcs = [self.try_deleting_codon, self.try_deleting_tr, self.try_deleting_td]
        shuffle(funcs)

        for func in funcs:
            hit = func()
            if hit:
                return hit

    def rows_to_rows_in_rowspan(self):
        rows_to_rows = {}
        for row, tr in enumerate(self.rowspan):
            if tr is None:
                continue

            for col, span in enumerate(tr):
                if span is None:
                    continue

                for i in range(row, row + span):
                    if i not in rows_to_rows:
                        rows_to_rows[i] = []
                    rows_to_rows[i].append(row)                    

        return rows_to_rows

    def rows_in_rowspan(self):
        rows = set()
        for row, tr in enumerate(self.rowspan):
            if tr is None:
                continue

            for col, span in enumerate(tr):
                if span is None:
                    continue

                for i in range(row, row + span):
                    rows.add(i)

        return rows

    def try_deleting_tr(self):
        interval = EmptySet()
        hasNext = set()
        illegal_rows = self.rows_in_rowspan() | self.rows_in_seq_id_header(hasNext) | self.rows_in_column_header(hasNext) 
        for row, tr in enumerate(self.text):
            start = self.indexOf(row, 0, 0, 0)
            stop = start + len(self.textContent(tr))

            if any(self.sequence_tag[i] or self.seq_id_tag[i] for i in range(start, stop)):
                continue

            for i in range(start, stop):
                if LexiconTrait.is_header(self.lexicon_input[i]):
                    row, col = self.physical_index_inputs[i][:2]

                    for j in range(i + 1, stop):
                        if self.is_beginning_of_consecutive_digits[j]:
                            _row, _col = self.physical_index_inputs[j][:2]
                            if row == _row and col == _col:
                                break
                    else:
                        #no id is detected
                        break
            else:
                #id is detected for each header:
                if row in illegal_rows:
                    continue

                interval |= Range(row, row + 1)

            #no id is detected

        if interval.is_EmptySet:
            return

        if interval.is_Range:
            args = interval.batches(5)
        else:
            args = []
            for arg in interval.args:
                args += arg.batches(5)

        interval = args[random.randrange(0, len(args))]

        self.shift_codon(interval)
        return 'plainText'

    def try_deleting_td(self):
        cell = []

        hasNext = set()
        illegal_rows = self.rows_in_rowspan() | self.rows_in_seq_id_header(hasNext) | self.rows_in_column_header(hasNext)
        for row, tr in enumerate(self.text):
            if len(tr) == 1:#avoid deleting the whole row!
                continue

            start0 = self.indexOf(row, 0, 0, 0)
            stop0 = start0 + len(self.textContent(tr)) + 1
            stop0 = min(stop0, self.seq_length)
            for col, td in enumerate(tr):
                start = self.indexOf(row, col, 0, 0)

                if any(LexiconTrait.is_header(self.lexicon_input[i]) or self.sequence_tag[i] or self.seq_id_tag[i] for i in range(start, stop0)):
                    continue

                if row in illegal_rows:
                    continue

                cell.append((row, col))

        if not cell:
            return

        row, col = cell[random.randrange(0, len(cell))]

        del self.text[row][col]

        if row < len(self.rowspan) and self.rowspan[row] and col < len(self.rowspan[row]):
            del self.rowspan[row][col]

        if row < len(self.colspan) and self.colspan[row] and col < len(self.colspan[row]):
            del self.colspan[row][col]

        if row < len(self.align) and self.align[row] and col < len(self.align[row]):
            del self.align[row][col]

        if row < len(self.valign) and self.valign[row] and col < len(self.valign[row]):
            del self.valign[row][col]

        if row < len(self.style) and self.style[row] and col < len(self.style[row]):
            del self.style[row][col]

        if row < len(self.thead) and self.thead[row] and col < len(self.thead[row]):
            del self.thead[row][col]

        self.clear_cache()

        return 'plainText'

    def check_if_intersected_with_the_rest(self, i, interval):

        subset = []
        for _i, last in enumerate(self.codon):
            if _i == i:
                continue

            ranges = EmptySet()
            while True:
                seq = last['seq']
                row = seq['row']
                ranges |= Range(row, row + 1)

                if 'id' in last:
                    id = last['id']
                    row = id['row']
                    ranges |= Range(row, row + 1)

                if 'next' in last:
                    last = last['next']
                else:
                    break

            if ranges in interval:
                subset.append(_i)
                continue

            if not ranges & interval:
                continue

            return True

        subset.reverse()
        return subset            

    def try_deleting_codon(self):
        codon = self.codon

        suitable_rows = self.detect_suitable_rows()
        if not suitable_rows:
            return

        rows_to_rows_in_rowspan = self.rows_to_rows_in_rowspan()

        if len(suitable_rows) == 1:
            i, rows, row_id = suitable_rows[0]
            rows = [*rows]
            rows.sort()
            if row_id <= rows[0]:
                if len(rows) > 1:
                    index = random.randrange(1, len(rows))

                    rowStart = rows[index]
                    delta = rowStart - rows[index - 1]
                    rowStop = rowStart + delta
                    if index + 1 < len(rows):
                        rowStop = min(rowStop, rows[index + 1])

                    self.delete_codon_at(codon[i], rowStart)
                    self.shift_codon(Range(rowStart, rowStop))

                    return 'discontinuousBlock'
                else:
                    self.modify_continuous_codon(codon[i])
                    return 'singleEntity'
            return

        if len(suitable_rows) == 2:
            (i, rows_i, row_id_i), (j, rows_j, row_id_j) = suitable_rows
            rows_i = [*rows_i]
            rows_i.sort()

            rows_j = [*rows_j]
            rows_j.sort()

            if row_id_i <= rows_i[0] and row_id_j <= rows_j[0]:
                pairs = []

                for t in range(-1, max(-len(rows_i), -len(rows_j)) - 1, -1):
                    if t - 1 >= -len(rows_i) and rows_j[t] > rows_i[t - 1] and t - 1 >= -len(rows_j) and rows_i[t] > rows_j[t - 1]:
                        pairs.append((len(rows_i) + t, len(rows_j) + t))
                    else:
                        break

                if pairs:
                    pair = pairs[random.randrange(0, len(pairs))]
                    index_i, index_j = pair

                    rowStart = rows_i[index_i]
                    rowStop = rows_j[index_j]

                    self.delete_codon_at(codon[i], rowStart)
                    self.delete_codon_at(codon[j], rowStop)

                    if rowStop < rowStart:
                        rowStart, rowStop = rowStop, rowStart
                        rows_i, rows_j = rows_j, rows_i
                        index_i, index_j = index_j, index_i

                    delta = max(rows_i[index_i] - rows_i[index_i - 1], rows_j[index_j] - rows_j[index_j - 1])
                    rowStop = rowStart + delta

                    if index_i + 1 < len(rows_i):
                        rowStop = min(rowStop, rows_i[index_i + 1])

#                     if index_j + 1 < len(rows_j):
#                         rowStop = min(rowStop, rows_j[index_j + 1])

                    self.shift_codon(Range(rowStart, rowStop))

#                     print(self.website, '\nis augmented')
                    return 'comparison'

        if len(suitable_rows) <= 3:
            indices = [*range(len(suitable_rows))]
            shuffle(indices)
            for index in indices:
                i, rows, row_id = suitable_rows[index]
                rows = [*rows]
                rows.sort()

                if row_id <= rows[0] and len(rows) > 1:
                    index = random.randrange(1, len(rows))

                    rowStart = rows[index]
                    delta = rowStart - rows[index - 1]
                    rowStop = rowStart + delta
                    if index + 1 < len(rows):
                        rowStop = min(rowStop, rows[index + 1])

                    interval = Range(rowStart, rowStop)
                    subset = self.check_if_intersected_with_the_rest(i, interval)
                    if subset == True:
                        ...
                    else:
                        self.delete_codon_at(codon[i], rowStart)                    
                        for j in subset:
                            del self.codon[j]

                        self.shift_codon(interval)

                        return 'discontinuousBlock'

        for i, rows, row_id in suitable_rows:
            if row_id >= 0:
                rows.add(row_id)

            rowStart = min(rows)
            rowStop = max(rows) + 1
            interval = Range(rowStart, rowStop)

            subset = self.check_if_intersected_with_the_rest(i, interval)
            if subset == True:
                ...
            else:
                std.binary_insert(subset, i, lambda a, b: b - a)
                if len(subset) < len(codon):
                    for j in subset:
                        del codon[j]

                    self.shift_codon(interval)
                    return 'continuousBlock'


    def augment(self, augment_type='', limit=2600):
        codon = self.codon
        if self.seq_length >= limit:
            _augment_type = self.try_deleting()
            if _augment_type:
                return self.augment(_augment_type)

#             return True
            print(f"url = \nhttp://localhost:5000/codon.php?pn={self.pn}&mysql=true")
            print(f'skipping {self.pn} since batchTagger.seq_length = {self.seq_length} > {limit}')
            raise

        if len(self.header_id_indices) > 210:
            _augment_type = self.try_deleting()
            if _augment_type:
                return self.augment(_augment_type)

            self.debug('len(header_id_indices) = %s' %  len(self.header_id_indices))
            raise

        if len(self.line_start_indices) > 210:
            _augment_type = self.try_deleting()
            if _augment_type:
                return self.augment(_augment_type)

#             return True
            self.debug('len(line_start_indices) = %s' %  len(self.line_start_indices))
            raise

        indices = [*range(len(codon))]
        random.shuffle(indices)

        for i in indices:
            last = codon[i]
            type = last['type']

            lasts = self.lasts(last)
            indices = [*range(len(lasts))]
            random.shuffle(indices)

            for i in indices:
                last = lasts[i]
                if self.augment_last(last, type):
                    self.clear_cache()
                    augment_type = 'swap'
                    break 

        return augment_type

    @computed
    def tagger(self):
        return AhocorasickTagger(self.text, textContent=self.unicode)

    @computed
    def unicode(self):
        return '\v'.join(['\t'.join(['\n'.join(td) for td in tr]) for tr in self.text])

    @computed
    def seq_length(self):
        return len(self.unicode)

    @computed
    def unicode_input(self):
        return [ord(code) for code in self.unicode]

    def start_of_sequence(self, triple, next_triple):
        offsetStart = triple.offsetStart
        offsetStop = triple.offsetStop
        if offsetStop - offsetStart == 4:
            if self.unicode[offsetStart] == '\n' and self.unicode[offsetStop] == '\n' and self.unicode[next_triple.offsetStart] == '\n':
                return True

            if self.unicode[offsetStart] == '\u2003' and self.unicode[offsetStop] == '\v' and self.unicode[next_triple.offsetStart] == '\t':
                return True

    def end_of_sequence(self, triple, prev_triple):
        offsetStart = triple.offsetStart
        offsetStop = triple.offsetStop
        if offsetStop - offsetStart == 4:
            if self.unicode[offsetStart] == '\n' and (offsetStop >= self.seq_length or self.unicode[offsetStop] in ('\n', '\t', '\v')) and self.unicode[prev_triple.offsetStop] == '\n':
                return True

            if self.unicode[offsetStart] == '\t' and \
            (offsetStop == self.seq_length or \
             offsetStop < self.seq_length and self.unicode[offsetStop] == '\v' or \
             offsetStop + 1 == self.seq_length and self.unicode[offsetStop] == ' ' or \
             offsetStop + 1 < self.seq_length and self.unicode[offsetStop] == ' ' and self.unicode[offsetStop + 1] == '\v') and \
            self.unicode[prev_triple.offsetStop] == '\v':
                return True

    def look_for_sequence(self, lexicon_input, offsetStop, kwargs):
        row, col, line, offset = self.index_inputs[offsetStop - 1]
        row, col = self.physical_indices(row, col)
        row -= 1
        if row >= 0 and col >= 0 and col < len(self.text[row]):
            text = self.text[row][col]
            if len(text) == 1:
                m = re.search('(seq|sequence|seq(?:\.|\s+))$', text[-1].lower())
                if m:
                    textHit = m[1]
                    line = len(text) - 1
                    stop = len(text[line])
                    start = stop - len(textHit)
                    start = self.indexOf(row, col, line, start)
                    self.assign_tag('header', lexicon_input, start, start + len(textHit) + 1, skipLast=True)
                    kwargs['skipHead'] = True
                    return True

    def look_for_sequence_on_the_right(self, lexicon_input, offsetStop):
        row, col, line, offset = self.index_inputs[offsetStop - 1]
        row, col = self.physical_indices(row, col)
        col += 1
        if row >= 0 and col >= 0 and col < len(self.text[row]):
            text = self.text[row][col]
            if len(text) == 1:
                m = re.search('(sequence)$', text[0].lower())
                if m:
                    return True

    def look_for_number(self, lexicon_input, offsetStop, kwargs):
        row, col, line, offset = self.index_inputs[offsetStop - 1]
        row, col = self.physical_indices(row, col)
        row += 1
        if row < len(self.text) and col >= 0 and col < len(self.text[row]):
            text = self.text[row][col]
            m = re.search('^(no:|no\.|no|number)', text[0].lower())
            if m:
                textHit = m[0]
                start = self.indexOf(row, col, 0, 0)
                self.assign_tag('header', lexicon_input, start - 1, start + len(textHit), skipHead=True)
                kwargs['skipLast'] = True
                return True

    @computed
    def lexicon_input(self):
        lexicon_input = [0] * self.seq_length

        tagger = self.tagger
        headers, phrases, triples, codons, fields, numbers = tagger.extract_all()

        for header in headers:
            offsetStart = header.offsetStart
            offsetStop = header.offsetStop
            assert offsetStart < offsetStop

            subphrase = self.tagger.textContent[offsetStart:offsetStop]
            kwargs = {}
            if subphrase in ('\tid\t', '\tid\v', '\tid#\t', '\tid#\v',
                             '\vid\t', '\vid \t', '\vid#\t', '\vid #\t',
                             '\tidentification\t'):
                if not self.look_for_sequence(lexicon_input, offsetStop, kwargs) and not self.look_for_sequence_on_the_right(lexicon_input, offsetStop):
                    if subphrase in ('\tidentification\t',):
                        phrases.append(header)
                    continue

                self.look_for_number(lexicon_input, offsetStop, kwargs)

            elif subphrase in ('\tid no\t', '\tid no.\t', '\tid no.\v', '\tid. no.', '\tid no:', 
                               '\vid no\t', '\vid no.\t',                            '\vid no:',):

                if not self.look_for_sequence(lexicon_input, offsetStop, kwargs):
                    continue

            elif subphrase in ('seq id\t', 'seq. id\t', 
                               'seq id\v', 'seq. id\v', 'seq id \v', 'seo id\v'):
                self.look_for_number(lexicon_input, offsetStop, kwargs)

            elif subphrase in ('\v#\t',):
                if not self.look_for_sequence_on_the_right(lexicon_input, offsetStop):
                    continue

                offsetStart += 1

            elif subphrase in ('id\v',):
                if offsetStart and self.unicode[offsetStart - 1] in '\t\v':
                    if not self.look_for_sequence(lexicon_input, offsetStop, kwargs) and not self.look_for_sequence_on_the_right(lexicon_input, offsetStop):
                        if subphrase in ('\tidentification\t',):
                            phrases.append(header)
                        continue

                    offsetStart -= 1
                    self.look_for_number(lexicon_input, offsetStop, kwargs)
                else:
                    continue

            elif subphrase in ('id no\t', 'id no.\t', 'id no:\t',
                               'id no\v', 'id no.\v', 'id no:\v'):
                if offsetStart and self.unicode[offsetStart - 1] in '\t\v':
                    if not self.look_for_sequence(lexicon_input, offsetStop, kwargs):
                        continue
                    offsetStart -= 1
                else:
                    continue

            elif subphrase in ('序列',):
                hit = False
                for j in range(offsetStop, self.seq_length):
                    if self.unicode[j].isdigit():
                        hit = True
                        break

                    if self.unicode[j] != ' ':
                        break

                if not hit:
                    continue

            self.assign_tag('header', lexicon_input, offsetStart, offsetStop, **kwargs)

        for i, triple in enumerate(triples):
            offsetStart = triple.offsetStart
            offsetStop = triple.offsetStop

#             if self.unicode[offsetStart:offsetStop] == '\tPhe':
#                 print(self.unicode[offsetStart:offsetStop])

            hit = False
            if i:
                if offsetStart - triples[i - 1].offsetStop <= 8:
                    hit = True
                elif self.end_of_sequence(triple, triples[i - 1]):
                    newlineCnt = 0
                    for j in range(triples[i - 1].offsetStop + 1, offsetStart):
                        if self.unicode[j] in ('\t', '\v'):
                            break

                        if self.unicode[j] == '\n':
                            newlineCnt += 1

                    if newlineCnt <= 1:
                        if i >= 5:
                            for j in range(triples[i - 5].offsetStart, triples[i - 1].offsetStop):
                                if self.unicode[j] in ('\n', '\t', '\v'):
                                    break
                            else:
                                hit = True

            if not hit and i + 1 < len(triples):
                if triples[i + 1].offsetStart - offsetStop <= 8:
                    hit = True
                elif self.start_of_sequence(triple, triples[i + 1]):
                    newlineCnt = 0
                    for j in range(offsetStop + 1, triples[i + 1].offsetStart):
                        if self.unicode[j] in ('\t', '\v'):
                            break

                        if self.unicode[j] == '\n':
                            newlineCnt += 1

                    if newlineCnt <= 1:
                        if i + 5 < len(triples):
                            for j in range(triples[i + 1].offsetStart + 1, triples[i + 5].offsetStop):
                                if self.unicode[j] in ('\n', '\t', '\v'):
                                    break
                            else:
                                hit = True

            if not hit:
                continue

            if offsetStop - offsetStart > 3:
                if self.unicode[offsetStart] == '(':
                    lexicon_input[offsetStart] = LexiconTrait.triple_space.value

                    if self.unicode[offsetStop - 1] == ')':
                        if offsetStop < self.seq_length and self.unicode[offsetStop].isdigit():
                            lexicon_input[offsetStop] = LexiconTrait.triple_space.value
                else:
                    if self.unicode[offsetStart].isalpha() or i and not offsetStart  - triples[i - 1].offsetStop:
                        lexicon_input[offsetStart] = LexiconTrait.triple_space.value
                offsetStart += 1

            self.assign_tag('triple', lexicon_input, offsetStart, offsetStop)

        cellsHit = {}
        column2Row = []
        columns = []
        for key in codons:
            columns.append(['codon', key])

        for key in fields:
            columns.append(['field', key])

        for key in numbers:
            columns.append(['number', key])

        for _, key in columns:
            offsetStart = key.offsetStart
            offsetStop = key.offsetStop
            assert offsetStart < offsetStop
            row, col, *_ = self.index_inputs[offsetStart]
            column2Row.append(row)

            if row not in cellsHit:
                cellsHit[row] = {}

            cellsHit[row][col] = True

        rowsHit = []
        for row in cellsHit:
            if len(cellsHit[row]) > 1:
                rowsHit.append(row)

        indexToDelete = []
        for index in range(len(column2Row)):
            if column2Row[index] not in rowsHit:
                indexToDelete.append(index)

        indexToDelete.reverse()
        for index in indexToDelete:
            phrases.append(columns[index][1])
            del columns[index]

        for type, key in columns:
            offsetStart = key.offsetStart
            offsetStop = key.offsetStop

            if self.unicode[offsetStart] == '\t':
                offsetStart += 1

            self.assign_tag(type, lexicon_input, offsetStart, offsetStop)

        for phrase in phrases:
            self.assign_tag('phrase', lexicon_input, phrase.offsetStart, phrase.offsetStop)

        return lexicon_input

    def assign_tag(self, tag, lexicon_input, offsetStart, offsetStop, skipLast=False, skipHead=False):
        if not skipLast:
            if not lexicon_input[offsetStop - 1]:
                lexicon_input[offsetStop - 1] = getattr(LexiconTrait, f'{tag}_end').value

        for i in range(offsetStart + 1, offsetStop - 1):
            if not lexicon_input[i]:
                lexicon_input[i] = getattr(LexiconTrait, f'{tag}_mid').value

        if not skipHead:
            if not lexicon_input[offsetStart]:
                lexicon_input[offsetStart] = getattr(LexiconTrait, f'{tag}_beg').value

    @computed
    def ctype_input(self):
        return [getattr(CType, unicodedata.category(ch)).value for ch in self.unicode]

    @computed
    def style_input(self):
        style_input = [0] * self.seq_length

        style = self.style
        offsetStart = [None] * len(self.text)

        stopsAbsolute = self.tagger.stopsAbsolute
        for start, stop, line, col, row in stopsAbsolute:

            if offsetStart[row] is None:
                offsetStart[row] = []

            if col >= len(offsetStart[row]):
                offsetStart[row] += [None] * (col + 1 - len(offsetStart[row]))

            if offsetStart[row][col] is None:
                offsetStart[row][col] = []

            if line >= len(offsetStart[row][col]):
                offsetStart[row][col] += [None] * (line + 1 - len(offsetStart[row][col]))

            offsetStart[row][col][line] = start

        def write_style_input(start, domain, code):
            for pos in range(start + domain['start'], start + domain['stop']):
                style_input[pos] |= code

        for row, tr in enumerate(style):
            if tr is None:
                continue

            if row >= len(self.text):
                continue

            for col, td in enumerate(tr):
                if td is None:
                    continue

                if col >= len(self.text[row]):
                    continue

                for line, cell in enumerate(td):
                    if cell is None:
                        continue

                    if line >= len(self.text[row][col]):
                        continue

                    try:
                        start = offsetStart[row][col][line]
                    except IndexError:
                        continue

                    for tag, domain in cell.items():
                        try:
                            code = StyleTag[tag]
                        except Exception as e:
                            print("illegal style tag detected:", e)
                            continue

                        strlen = len(self.text[row][col][line])
                        if 'args' in domain:
                            for domain in domain['args']:
                                domain['stop'] = min(domain['stop'], strlen)
                                write_style_input(start, domain, code)
                        else:
                            domain['stop'] = min(domain['stop'], strlen)
                            write_style_input(start, domain, code)

        return style_input

    @computed
    def header_rows(self):
        hasNext = set()
        self.rows_in_seq_id_header(hasNext)
        return self.rows_in_column_header(hasNext)

    @computed
    def thead_input(self):
        thead_input = [0] * self.seq_length

        rows_in_thead = self.header_rows
        for pos in range(self.seq_length):
            row = self.index_inputs[pos][0]
            if row in rows_in_thead:
                thead_input[pos] = LexiconTrait.column_type(self.lexicon_input[pos])

        return thead_input

    max_row = 256
    max_col = 256
    max_line = 576
    max_offset = 1024

    @computed
    def row_input(self):
        return [indices[0] for indices in self.index_inputs]

    @computed
    def col_input(self):
        return [indices[1] for indices in self.index_inputs]


    def shift(self, logicalCell, row, col, rowspan, colspan=1):
        logicalCell[row][col].rowspan = rowspan

        if colspan > 1:
            logicalCell[row][col].colspan = colspan
            std.splice(logicalCell[row], col + 1, 0, *[None] * (colspan - 1))

            for logical_col in range(col + colspan, len(logicalCell[row])):
                if logicalCell[row][logical_col]:
                    logicalCell[row][logical_col].shift(colspan - 1)

        for logical_row in range(row + 1, row + rowspan):
            if logical_row < len(logicalCell):
                if col < len(logicalCell[logical_row]):
                    std.splice(logicalCell[logical_row], col, 0, *[None] * colspan)

                for logical_col in range(col + 1, len(logicalCell[logical_row])):
                    if logicalCell[logical_row][logical_col]:
                        logicalCell[logical_row][logical_col].shift(colspan)

    def shift_cols(self, logicalCell, row, col, colspan):
        logicalCell[row][col].colspan = colspan

        for _ in range(colspan - 1):
            logicalCell[row].insert(col + 1, None)

        for logical_col in range(col + colspan, len(logicalCell[row])):
            if logicalCell[row][logical_col]:
                logicalCell[row][logical_col].shift(colspan - 1)

    def interval_by_cell_ranges(self, row, colStart, colStop):
        if colStop > len(self.text[row]):
            colStop = len(self.text[row])

        if colStart < 0:
            colStart = 0

        if colStart >= colStop:
            return 0, 0

        start, _stop = self.interval_by_cell_coordinates(row, colStart)
        _start, stop = self.interval_by_cell_coordinates(row, colStop - 1)
        return start, stop

    def interval_by_cell_coordinates(self, row, col):
        if col >= len(self.text[row]):
            return 0, 0

        strlen = sum(len(line) + 1 for line in self.text[row][col])
        start = self.indexOf(row, col, 0, 0)
        stop = start + strlen - 1
        return start, stop

    def interval_by_row_coordinates(self, row):
        strlen = sum(sum(len(line) + 1 for line in td) for td in self.text[row])
        start = self.indexOf(row, 0, 0, 0)
        stop = start + strlen - 1
        return start, stop

    def seq_id_pairs_from_interval(self, start, stop):

        header_start = None
        arr = []
        for i in range(start, stop):
            if LexiconTrait.is_header(self.lexicon_input[i]):
                if header_start is None:
                    header_start = i
            elif header_start is not None:
                arr.append(('header', header_start, i))
                header_start = None
            elif self.is_beginning_of_consecutive_digits[i]:
                arr.append(('digit', i, i + 1))

        return arr

    def seq_length_from_cell(self, row, col):
        if col >= len(self.text[row]):
            return 0

        start, stop = self.interval_by_cell_coordinates(row, col)

        length = 0
        for i in range(start, stop):
            if self.sequence_tag[i]:
                if self.unicode[i].isalpha():
                    length += 1

        return length        

    def codon_type_from_cell(self, row, col):
        if row < 0 or row >= len(self.text) or col >= len(self.text[row]):
            return

        return self.codon_type_from_range(*self.interval_by_cell_coordinates(row, col))

    def has_seq_id_in_row(self, row):
        if row < 0 or row >= len(self.text):
            return
        return any(self.is_beginning_of_consecutive_digits[slice(*self.interval_by_row_coordinates(row))])

    def has_seq_id_in_cell(self, row, col):
        if row < 0 or row >= len(self.text) or col >= len(self.text[row]):
            return

        return any(self.is_beginning_of_consecutive_digits[slice(*self.interval_by_cell_coordinates(row, col))])

    def has_seq_id_header_in_cell(self, row, col):
        if row < 0 or row >= len(self.text) or col >= len(self.text[row]):
            return

        return any(LexiconTrait.is_header(self.lexicon_input[i]) for i in range(*self.interval_by_cell_coordinates(row, col)))

    def has_seq_id_header_in_row(self, row):
        if row < 0 or row >= len(self.text):
            return

        return any(LexiconTrait.is_header(self.lexicon_input[i]) for i in range(*self.interval_by_row_coordinates(row)))

    def has_other_columns(self):
        for row in self.header_rows:
            if len(self.text[row]) > 2:
                return True 

    def is_blank_cell(self, row, col):
        if row >= len(self.text) or col >= len(self.text[row]):
            return True
        text = '\n'.join(self.text[row][col])
        return not text or text.isspace()

    def is_digit_cell(self, row, col):
        if col >= len(self.text[row]):
            return False

        text = '\n'.join(self.text[row][col])
        text = re.split(r'[\s*]+', text)

        count = 0
        for t in text:
            if not t:
                continue

            if t.isdigit():
                count += 1
                continue

            if t.lower() == 'stop':
                count += 1
                continue

            if re.fullmatch('(−|-)\d+', t):
                count += 1
                continue

            return False

        return count

    @computed
    def physical_index_inputs(self):
        row_input = [None] * (self.seq_length + 1)
        col_input = [None] * (self.seq_length + 1)            
        line_input = [None] * (self.seq_length + 1)
        offset_input = [None] * (self.seq_length + 1)

        i = 0
        if len(self.text) > BatchAhocorasickTagger.max_row:
            print("len(self.text) > BatchAhocorasickTagger.max_row: %s > %s" % (len(self.text), BatchAhocorasickTagger.max_row))

        rows = len(self.text)
        cols = max(len(tr) for tr in self.text)
        if rows <= 1 and cols <= 1:
            print(f"input should be a table of {rows} * {cols} which should be at least 2, {self.website}")

        for row, tr in enumerate(self.text):
            if len(tr) > self.max_col:
                print("warning: len(tr) > self.max_col: %s > %s" % (len(tr), self.max_col))

            for col, td in enumerate(tr):
                if len(td) > self.max_line:
                    print("warning: len(td) = %d > %d" % (len(td), self.max_line))

                for line, sent in enumerate(td):
                    if len(sent) > self.max_offset:
                        print("warning: len(sent) = %d > %d" % (len(sent), self.max_offset))

                    for offset in range(len(sent) + 1):
                        row_input[i] = row
                        col_input[i] = col
                        line_input[i] = line
                        offset_input[i] = offset

                        i += 1

        row_input.pop()
        col_input.pop()
        line_input.pop()
        offset_input.pop()

        return [*zip(row_input, col_input, line_input, offset_input)]

    @computed  
    def cell_coordinates(self):
        logicalCell = []
        physicalCell = []
        for row, tr in enumerate(self.text):
            logicalCell.append([])
            physicalCell.append([])
            for col, td in enumerate(tr):
                logicalCell[row].append([])
                physicalCell[row].append([])

                logicalCell[row][col] = LogicalCell(row, col, 1, 1, row, col)
                text = []
                for line, sent in enumerate(td):
                    text.append([])

                    for offset in range(len(sent) + 1):
                        char = {}
                        if offset < len(sent):
                            char['char'] = sent[offset]
                        elif line < len(td) - 1:
                            char['char'] = '\n'
                        elif col < len(tr) - 1:
                            char['char'] = '\t'
                        else:
                            char['char'] = '\v'

                        char['line'] = line
                        char['offset'] = offset

                        text[line].append(char)

                logicalCell[row][col].text = text
                physicalCell[row][col] = logicalCell[row][col]

        for physical_row, tr in enumerate(physicalCell):
            for physical_col, td in enumerate(tr):
                rowspan = self.getRowspan(physical_row, physical_col)
                colspan = self.getColspan(physical_row, physical_col)

                if rowspan > 1:
                    self.shift(logicalCell, td.row, td.col, rowspan, colspan)

                elif colspan > 1:
                    self.shift_cols(logicalCell, td.row, td.col, colspan)

        cols = max(len(tr) for tr in logicalCell)
        rows = len(logicalCell)
        col_deleted = []
        for col in range(cols - 1, -1, -1):
            table_column = [tr[col] if col < len(tr) else None for tr in logicalCell]
            if all(column == None for column in table_column):
                col_deleted.append(col)

                for row in range(rows):
                    for prev_col in range(col - 1, -1, -1):
                        diff = col - prev_col
                        if prev_col < len(logicalCell[row]) and logicalCell[row][prev_col]:
                            if logicalCell[row][prev_col].colspan > diff:
                                logicalCell[row][prev_col].colspan -= 1
                                break

                for col in range(col + 1, cols):
                    for row in range(rows):
                        if col < len(logicalCell[row]) and logicalCell[row][col]:
                            logicalCell[row][col].col -= 1

        if col_deleted:
            col_deleted.reverse()
            for col in col_deleted:
                for row in range(rows):
                    if col < len(logicalCell[row]):
                        del logicalCell[row][col]

        return logicalCell, physicalCell

    @computed
    def logicalCell(self):
        return self.cell_coordinates[0]

    @computed
    def physicalCell(self):
        return self.cell_coordinates[1]

    def physical_indices(self, row, col):
        logicalCell = self.logicalCell
        if row < len(logicalCell):
            cell = logicalCell[row]
            if col < len(cell):
                cell = cell[col]
                return cell.physical_row, cell.physical_col

        return None, None

    def logical_indices(self, row, col):
        physicalCell = self.physicalCell
        if row < len(physicalCell):
            cell = physicalCell[row]
            if col < len(cell):
                cell = cell[col]
                return cell.row, cell.col

        return None, None

    @computed
    def index_inputs(self):
        '''
        return the logical row, logical col of the character in the table, not the physical row, physical col!
        '''        
        if self.rowspan or self.colspan or self.align:
            row_input = [None] * (self.seq_length + 1)
            col_input = [None] * (self.seq_length + 1)
            line_input = [None] * (self.seq_length + 1)
            offset_input = [None] * (self.seq_length + 1)

            #http://localhost:5000/codon.php?pn=EP20179456NWA2-tabl0034-xml&mysql=true
            physicalCell = self.physicalCell
            i = 0
            for tr in physicalCell:
                for td in tr:
                    for line in td.text:
                        for char in line:
                            row_input[i] = td.row
                            col_input[i] = td.col
                            line_input[i] = char['line']
                            offset_input[i] = char['offset']
                            i += 1

            if self.align:
                logicalCell = self.logicalCell
                for row, tr in enumerate(self.align):
                    if tr is None:
                        continue

                    for col, align in enumerate(tr):
                        if align == 'center':
                            colspan = self.getColspan(row, col)
                            if colspan > 1:
                                if row >= len(self.text):
#                                     print(f"illegal align at row = {row} >= rows = {len(self.text)}")
                                    continue

                                if col >= len(self.text[row]):
#                                     print(f"illegal align at col = {col} >= cols = {len(self.text[row])}")
                                    continue

                                cellText = self.text[row][col]

                                td = physicalCell[row][col]
                                max_length = LogicalCell.col_width(logicalCell, td.col, td.col + colspan)

                                average_col_width = max_length / colspan
                                start = self.indexOf(row, col, 0, 0)
                                for line in range(len(cellText)):

                                    length = len(cellText[line]) + 1
                                    offset = (max_length - length) // 2

                                    for j in range(length):
                                        offset_input[start + j] += offset
#                                         http://localhost:5000/codon.php?pn=EP20179456NWA2-tabl0073-xml&mysql=true
                                        col_input[start + j] += int(offset_input[start + j] / average_col_width)

                                    start += length

            row_input.pop()
            col_input.pop()
            line_input.pop()
            offset_input.pop()

            return [*zip(row_input, col_input, line_input, offset_input)]

        else:
            return self.physical_index_inputs

    @property
    def json(self):
        return dict(pn=self.pn, text=self.text, rowspan=self.jsonify_rowspan(), colspan=self.jsonify_colspan(), align=self.jsonify_align(), valign=self.jsonify_valign(), style=self.jsonify_style(), thead=self.jsonify_thead(), codon=self.codon)

    def jsonify_rowspan(self):
        rowspan = {}
        for row, tr in enumerate(self.rowspan):
            if tr is None:
                continue

            if row not in rowspan:
                rowspan[row] = {}

            for col, td in enumerate(tr):
                if td is not None:    
                    rowspan[row][col] = td

        return rowspan

    def jsonify_colspan(self):
        colspan = {}
        for row, tr in enumerate(self.colspan):
            if tr is None:
                continue

            if row not in colspan:
                colspan[row] = {}

            for col, td in enumerate(tr):
                if td is not None:
                    colspan[row][col] = td

        return colspan

    def jsonify_align(self):
        align = {}
        for row, tr in enumerate(self.align):
            if tr is None:
                continue

            if row not in align:
                align[row] = {}

            for col, td in enumerate(tr):
                if td is not None:
                    align[row][col] = td

        return align

    def jsonify_valign(self):
        valign = {}
        for row, tr in enumerate(self.valign):
            if tr is None:
                continue

            if row not in valign:
                valign[row] = {}

            for col, td in enumerate(tr):
                if td is not None:
                    valign[row][col] = td

        return valign

    def jsonify_style(self):
        style = {}
        for row, tr in enumerate(self.style):
            if tr is None:
                continue

            if row not in style:
                style[row] = {}

            for col, td in enumerate(tr):

                if td is None:
                    continue

                if col not in style[row]:
                    style[row][col] = {}

                for line, sent in enumerate(td):
                    style[row][col][line] = sent

        return style

    def jsonify_thead(self):
        thead = {}
        for row, tr in enumerate(self.thead):
            if tr is None:
                continue

            if row not in thead:
                thead[row] = {}

            for col, td in enumerate(tr):
                if td is not None:
                    thead[row][col] = td

        return thead

    def getRowspan(self, *indices):
        span = std.getitem(self.rowspan, *indices) 
        if span:
            return span
        return 1

    def getColspan(self, *indices):
        span = std.getitem(self.colspan, *indices) 
        if span:
            return span
        return 1

    def getAlign(self, *indices):
        return std.getitem(self.align, *indices) 

    def getValign(self, *indices):
        return std.getitem(self.valign, *indices)

    def getStyle(self, *indices):
        return std.getitem(self.style, *indices)

    @computed
    def lengths(self):
        return self.tagger.lengths

    def seq_to_range(self, seq):
        row = seq['row']
        col = seq['col']
        lineStart = seq['lineStart']
        lineStop = seq['lineStop']
        offsetStart = seq['offsetStart']
        offsetStop = seq['offsetStop']

        length = offsetStop - offsetStart
        for line in range(lineStart, lineStop - 1):
            length += len(self.text[row][col][line]) + 1

        start = self.tagger.indexOf(row, col, lineStart, offsetStart)
        return start, start + length

    def prev_indices_to_next_indices(self):
        prev_index, prev_score = self.prev_index, self.prev_score
        next_indices = [[] for _ in range(self.seq_length)]
        for pos in range(len(prev_index) - 1, -1, -1):
            indices = prev_index[pos] #debug: self.unicode[pos:].startswith('D\v \v')
            for index in range(len(indices)):
                head = indices[index]
                if not head:
                    if not index:
                        hit = False

                        index += 1
                        head = indices[index]
                        head = -int(head)
                        if prev_score[pos][index] > 0.245:
                            if [*self.relation_index[pos]] == [*self.relation_index[pos - head]]:
                                hit = True
                            elif {*self.relation_index[pos]} == {*self.relation_index[pos - head]}:
                                if prev_score[pos][index] > 0.45:
                                    hit = True
                                elif self.unicode[pos - head + 1: pos].isspace():
                                    hit = True
                                elif self.unicode[pos - head + 1: pos] == '-' * (head - 1):
                                    hit = True

                        elif {*self.relation_index[pos]} == {*self.relation_index[pos - head]}:
                            spaces = self.unicode[pos - head + 1: pos]
                            if spaces.isspace() and spaces.startswith('\v'):
                                hit = True

                        if hit:
                            initial_score = prev_score[pos][0]
                            for j in range(index, len(indices)):
                                prev_score[pos][j] *= 1 - initial_score
                            next_indices[pos - head].append([head, prev_score[pos][index]])
                    break

                head = -int(head)
                next_indices[pos - head].append([head, prev_score[pos][index]])

        return next_indices

    @computed
    def next_indices(self):
        next_indices = [0] * self.seq_length
        for last in self.codon:

            ranges = []

            while True:
                seq = last['seq']

                ranges.append(self.seq_to_range(seq))

                if 'next' in last:
                    last = last['next']
                else:
                    break

            for i in range(len(ranges) - 1):
                start, stop = ranges[i]

                stop -= 1
                next_indices[start: stop] = [1] * (stop - start)

                next_indices[stop] = ranges[i + 1][0] - stop

        return next_indices

    @computed
    def prev_indices(self):
        codon = self.codon
        prev_indices = [0] * self.seq_length
        for last in codon:
            ranges = self.get_ranges(last)
            for i in range(1, len(ranges)):
                _stop = ranges[i - 1][1]
                start, stop = ranges[i]

                if any(self.sequence_tag[j] for j in range(_stop, start)):
#                     print('long distance discontinuous mention!')
                    continue

                prev_indices[start + 1: stop] = [-1] * (stop - start - 1)

                prev_indices[start] = _stop - 1 - start
                prev_index = prev_indices[start]
                SymmetricBoundAnalysis.add_lower_bound(prev_index)

                if prev_index <= SymmetricBoundAnalysis.lower_bound:
                    self.debug(f"warning: prev_index = {prev_index} is out of lower bound")

        return prev_indices

    @computed
    def prev_long_indices(self):
        prev_long_indices = [0] * self.seq_length
        seq_indices = self.seq_indices

        for last in self.codon:
            ranges = self.get_ranges(last)
            for i in range(1, len(ranges)):
                _stop = ranges[i - 1][1]
                start, stop = ranges[i]

                if any(self.sequence_tag[j] for j in range(_stop, start)):
                    _stop -= 1
                    prev = std.binary_search(seq_indices, _stop)
                    assert seq_indices[prev] == _stop

                    prev_long_indices[start:stop] = [prev] * (stop - start)

        return prev_long_indices

    @computed
    def next_long_indices(self):
        next_long_indices = [0] * self.seq_length
        seq_indices = self.seq_indices

        for last in self.codon:
            ranges = self.get_ranges(last)
            for i in range(len(ranges) - 1):
                _start, _stop = ranges[i]
                start, stop = ranges[i + 1]

                if any(self.sequence_tag[j] for j in range(_stop, start)):
                    stop -= 1
                    next = std.binary_search(seq_indices, stop)
                    assert seq_indices[next] == stop

                    next_long_indices[_start:_stop] = [next] * (_stop - _start)

        return next_long_indices

    @computed
    def is_beginning_of_consecutive_digits(self):
        import numpy as np
        from parsers.codon.seq_id import is_beginning_of_consecutive_digits
        return is_beginning_of_consecutive_digits(np, np.array(self.vocab_inputs), np.array(self.index_inputs))[0]

    @computed
    def is_cell_with_header(self):
        import numpy as np
        from parsers.codon.seq_id import is_beginning_of_consecutive_digits
        return is_beginning_of_consecutive_digits(np, np.array(self.vocab_inputs), np.array(self.index_inputs))[1]

    @computed
    def is_header_without_id(self):
        '''
        index starts with 1, not 0!
        '''

        import numpy as np
        from parsers.codon.seq_id import is_beginning_of_consecutive_digits
        return is_beginning_of_consecutive_digits(np, np.array([*zip(self.unicode_input, self.ctype_input, self.lexicon_input, self.style_input)]), np.array(self.index_inputs))[2]

    @computed
    def is_end_of_segment(self):
        is_tab = [self.unicode[i] in ('\t', '\v') for i in range(self.seq_length)]
        next_is_tab = is_tab[1:] + [True]
        return [not is_tab[i] and (self.sequence_tag[i] == 3 or self.sequence_tag[i] and next_is_tab[i]) for i in range(self.seq_length)]

    @computed
    def seq_indices(self):
        seq_indices = [-1]

        for i in range(self.seq_length):
            if self.is_end_of_segment[i]:
                seq_indices.append(i)

        return seq_indices

    @computed
    def digit_indices(self):
        indices = [-1]
        for i in range(self.seq_length):
            if self.is_beginning_of_consecutive_digits[i]:
                indices.append(i)

        return indices

    @computed
    def header_id_indices(self):
        indices = []
        for i in range(self.seq_length):
            if self.lexicon_input[i] in (4, 6) or self.is_beginning_of_consecutive_digits[i]:
                indices.append(i)

        return indices

    def pointer2text(self, seqs):
        return [self.unicode[slice(*args)] for args in seqs]

    @computed
    def is_beginning_of_newline(self):
        import numpy as np
        unicode_input = np.array(self.vocab_inputs)[:, 0]
        prev_unicode_input = np.concat([np.ones((1, ), np.int32) * ord('\n'), unicode_input[:-1]], -1)

#         10 == ord('\n')
#         11 == ord('\t')
#         12 == ord('\v')

        curr_is_notnewline = np.abs(unicode_input - ord('\n')) > 1

        prev_is_newline = np.abs(prev_unicode_input - ord('\n')) <= 1

        return curr_is_notnewline & prev_is_newline

    @computed
    def line_start_indices(self):
        line_start_indices = []
        for i in range(self.seq_length):
            if self.is_beginning_of_newline[i] and self.thead_input[i] == 0:
                line_start_indices.append(i)

        return line_start_indices

    @computed
    def is_row_start(self):
        import numpy as np
        index_inputs = np.array(self.index_inputs)
        row_input = index_inputs[:, 0]
        col_input = index_inputs[:, 1]
        prev_row_input = np.concat([[-1], row_input[:-1]], -1)

        return np.equal(row_input - prev_row_input, 1) & np.equal(col_input, 0)

    @computed
    def row_start_indices(self):
        row_start_indices = []
        for i in range(self.seq_length):
            if self.is_row_start[i]:
                row_start_indices.append(i)

        return row_start_indices

    @computed
    def thead_start_indices(self):
        thead_start_indices = []
        for i in range(self.seq_length):
            if self.is_beginning_of_newline[i] and self.thead_input[i] != 0:
                thead_start_indices.append(i)

        return thead_start_indices

    @property
    def website(self):
        return f"url = \nhttp://localhost/label/codon.php?pn={self.pn}&mysql=true"

    @computed
    def relation_ptr(self):
        relation_ptr = [0] * self.seq_length
        digit_indices = self.digit_indices

        id2Seq = {}
        idStr2Seq = {}
        for last in self.codon:
            sequences = []
            while True:
                seq = last['seq']
                sequences.append(seq)
                if 'next' in last:
                    last = last['next']
                else:
                    break

            if 'id' not in last:
                continue

            try:
                id_start, id_stop = self.seq_to_range(last['id'])
            except IndexError:
                self.debug("id does not exist:", last['id'])
                del last['id']
                self.modified = 'seqID'
                continue

            if self.ctype_input[id_start] != CType.Nd.value:
                self.debug("id does not exist:", self.unicode[id_start:id_stop])
                del last['id']
                self.modified = 'seqID'
                continue

            while id_stop < self.seq_length and self.unicode[id_stop].isdigit():
                print("WARNING: seq id must be consecutive digits:", self.unicode[id_start:id_stop], 'is followed by another digit', self.unicode[id_stop], '\ncheck', self.website)
                id_stop += 1
                self.modified = 'seqID'
                last['id']['offsetStop'] += 1

            while id_start and self.unicode[id_start - 1].isdigit():
                print("WARNING: seq id must be consecutive digits:", self.unicode[id_start:id_stop], 'is prepended by another digit', self.unicode[id_start - 1], '\ncheck', self.website)
                id_start -= 1
                self.modified = 'seqID'
                last['id']['offsetStart'] -= 1

            idStr = ''.join(self.unicode[id_start:id_stop])

            sequences = [self.seq_to_range(seq) for seq in sequences]

            if id_start in id2Seq:
                seqs = id2Seq[id_start]

                s1 = re.sub('[^a-zA-Z]', '', ''.join(self.pointer2text(seqs)))
                s2 = re.sub('[^a-zA-Z]', '', ''.join(self.pointer2text(sequences)))
                levenshtein_distance = Levenshtein.distance(s1, s2)
                if levenshtein_distance > 2:
                    print("duplicate id (%s) found for different sequences!" % idStr)
                    print("previous sequence:", s1)
                    print(" current sequence:", s2)
                    assert levenshtein_distance <= 2, "identical id detected since levenshtein_distance > 2"
            else:
                id2Seq[id_start] = sequences

            if idStr in idStr2Seq:
                seqs = idStr2Seq[idStr]

                s1 = re.sub('[^a-zA-Z]', '', ''.join(self.pointer2text(seqs)))
                s2 = re.sub('[^a-zA-Z]', '', ''.join(self.pointer2text(sequences)))
                levenshtein_distance = Levenshtein.distance(s1, s2)
                if levenshtein_distance > 2: 
                    print("duplicate id (%s) found for different sequences!" % idStr)
                    print("previous sequence:", s1)
                    print(" current sequence:", s2)

                    if abs(len(sequences) - len(seqs)) == 1:
                        if abs(sum(stop - start for start, stop in seqs) - sum(stop - start for start, stop in sequences)) == 3:
                            print("this might be caused by data augmentation, skipping")
                            continue

                    if levenshtein_distance > 2:
                        print("duplicate id detected since levenshtein_distance > 2, at", self.website)

            else:
                idStr2Seq[idStr] = sequences

            for args in sequences:
                for i in range(*args):
                    relation_ptr[i] = std.binary_search(digit_indices, id_start)
                    assert relation_ptr[i] < len(digit_indices) and digit_indices[relation_ptr[i]] == id_start, f"ERROR: illegal assignment of relation from \n{self.pointer2text(sequences)}\n to \n{idStr}, this may be caused by loss of header info, at row = {last['id']['row']}"

        return relation_ptr

    @computed
    def seq_id_tag(self):
        seq_id_tag = [0] * self.seq_length

        for last in self.codon:
            sequences = []
            while True:
                seq = last['seq']
                sequences.append(seq)
                if 'next' in last:
                    last = last['next']
                else:
                    break

            if 'id' not in last:
                continue

            id_start, id_stop = self.seq_to_range(last['id'])
            seq_id_tag[id_start:id_stop] = [1] * (id_stop - id_start)

        return seq_id_tag

    def get_ranges(self, codon):
        ranges = []

        last = codon
        while True:
            seq = last['seq']

            ranges.append(self.seq_to_range(seq))

            if 'next' in last:
                last = last['next']
            else:
                break

        i = 1
        while i < len(ranges):
            start, stop = ranges[i]
            prev_start, prev_stop = ranges[i - 1]
            if start <= prev_stop:
                self.debug("previous sequence", self.unicode[prev_start:prev_stop], 'is connected with the current sequence:', self.unicode[start:stop])

            if start - prev_stop == 1:
                if self.unicode[prev_stop] not in ('\t', '\v'):
                    self.debug("illegal char detect:", self.unicode[prev_stop], 'in between', self.unicode[prev_start:prev_stop], 'and', self.unicode[start:stop])

                    assert self.unicode[prev_stop] == ' '

                    last = codon

                    for _ in range(i - 1):
                        if 'next' in last:
                            last = last['next']
                        else:
                            break

                    next = last['next']
                    del last['next']
                    last['seq']['lineStop'] = next['seq']['lineStop']
                    last['seq']['offsetStop'] = next['seq']['offsetStop']

                    if 'id' in next:
                        last['id'] = next['id']

                    self.modified = True

                del ranges[i]
                ranges[i - 1] = (prev_start, stop)
            else:
                i += 1

        return ranges

    def determine_bayesian_score_from_corpus(self, codon, ascii_to_score):
        codon_type = self.codon_type(codon)
        for i, type in enumerate(codon_type):
            ascii_to_score[ord(self.unicode[i])][type] += 1

    def check_discontinuous_sequence(self):
        for last in self.codon:
            ranges = self.get_ranges(last)

            for i in range(1, len(ranges)):
                _start, _stop = ranges[i - 1]
                start, stop = ranges[i]

                row, col = self.physical_index_inputs[start][:2]
                _row, _col = self.physical_index_inputs[_start][:2]
                if col == _col and row - _row >= 2:
                    if any(self.sequence_tag[j] for j in range(_stop, start)):
                        assert any(self.prev_long_indices[j] for j in range(_stop, start)) or any(self.next_long_indices[j] for j in range(_stop, start)), 'illegal fragment inbetween two discontinuous sequences' 

    @computed
    def sequence_tag(self):
        sequence_tag = [0] * self.seq_length
        deletes = []
        for del_index, last in enumerate(self.codon):
            ranges = self.get_ranges(last)

            valid_char_cnt = 0
            for i, (start, stop) in enumerate(ranges):

                if i and i < len(ranges) - 1:
                    if stop - start < 2:
                        print("warning:", self.pointer2text(ranges), "contains subsequence too short:", self.unicode[start:stop], self.website)

                valid_char_cnt += len(re.sub('[^a-zA-Z]+', '', self.unicode[start:stop]))
                sequence_tag[start + 1: stop - 1] = [SequenceTag.sequence_mid.value] * (stop - start - 2)
                sequence_tag[start] = SequenceTag.sequence_beg.value
                sequence_tag[stop - 1] = SequenceTag.sequence_end.value

                unicode = self.unicode[start:stop]
                if not is_legal_char(unicode, 0):
                    self.debug("WARNING: the following sequence might not be normalized " + unicode)

                for j in range(stop - start):
                    if not (j and is_legal_char(unicode, j - 1) or is_legal_char(unicode, j)):
                        self.debug("WARNING: the following sequence might not be normalized " + unicode)

                if not is_legal_char(unicode, stop - start - 1):
                    self.debug("WARNING: the following sequence might not be normalized " + unicode)

            if not valid_char_cnt >= (9 if last['type'] == 'trigraphAA' else 7):
                deletes.append(del_index)
                self.debug("WARNING: the following sequence is too short:", self.pointer2text(ranges))

        if deletes:
            self.modified = 'shortCodon'
            deletes.reverse()
            for i in deletes:
                del self.codon[i]

        return sequence_tag

    @computed
    def codon_type(self):
        codon = self.codon
        codon_type = [0] * self.seq_length
        for last in codon:
            ctype = last['type']
            ranges = self.get_ranges(last)
            for i, (start, stop) in enumerate(ranges):
                if not i:
                    if not stop - start >= 1:
                        print('WARNING:', self.unicode[start:stop], 'might not be normalized')
                elif i < len(ranges) - 1:
                    if not stop - start >= 2:
                        print('WARNING:', self.unicode[start:stop], 'might not be normalized')
                else:
                    if not stop - start >= 1:
                        print('WARNING:', self.unicode[start:stop], 'might not be normalized')

                if ctype == 'nucleotide':
                    for i in range(start, stop):
                        if self.unicode[i] in nucleotide_correction_mapping:
                            self.vocab_inputs[i] = (ord(nucleotide_correction_mapping[self.unicode[i]]),) + self.vocab_inputs[i][1:]
                            self.augmented = True

                            print('WARNING:', self.unicode[start:stop], ' :: contains illegal nucleotide alphabet:', self.unicode[i], ', transform', self.unicode[i], 'to', nucleotide_correction_mapping[self.unicode[i]])

                elif ctype == 'trigraphAA':
                    for i in range(start, stop):
                        if not self.lexicon_input[i] >= 7:
                            self.debug("\n" + self.unicode[max(i - 5, start): min(i + 5, stop)] + ' is not a trigraph amino acid\n' + ' ' * (i - max(i - 5, start)) + '^')
                else:
                    if BatchAhocorasickTagger.check_singleAA:
                        assert ctype == 'singleAA'

                        substr = self.unicode[start:stop]
                        lexicon_input = self.lexicon_input[start:stop]

                        count = 0
                        for tag in lexicon_input:
                            if LexiconTrait.is_triple(tag):
                                count += 1

                        assert count / len(substr) < 0.9, f'{substr} might be a trigraphAA'

                codon_type[start: stop] = [getattr(CodonType, ctype).value] * (stop - start)

        return codon_type
    #precondition: row, col are in physical coordinates; 
    def indexOf(self, row, col, line, offset):
        return self.tagger.indexOf(row, col, line, offset)

    def coordinates(self, pos):
        assert pos < self.seq_length
        row, col, line, offset = self.tagger.coordinates(pos)
        assert offset >= 0
        assert offset <= len(self.text[row][col][line])
        return row, col, line, offset

    def codon_type_from_range(self, start, stop):
        return self.type_score[start:stop].sum(axis=0).argmax()

    def decode_continuous_sequence(self):
        sequence_tag = self.sequence_tag
        prev_index = self.prev_index
        seq_length = self.seq_length

        codon = []

        def increment(seq):
            _seq = seq.increment()
            if _seq is seq:
                return seq

            assert _seq
            codon[-1] = _seq

            return _seq

        def create_new_seq(i):
            row, col, line, offset = self.physical_index_inputs[i]
            _seq = Sequence(self, row, col, line, line + 1, offset, offset + 1, start=i)
            #if _seq is None:
                #print(row, col, line, offset)
            assert _seq
            codon.append(_seq)
            return _seq

        def look_behind(i):
            if self.unicode[i].isspace():
                return

            ctype_i = self.ctype_input[i]

            cnt = 0

            while i and not sequence_tag[i - 1] and LexiconTrait.ne_header_or_phrase(self.lexicon_input[i - 1]) and not self.unicode[i] in ('\n', '\t', '\v'):
                hit = False
                if self.ctype_input[i - 1] == ctype_i:
                    hit = True

                elif self.unicode[i - 1] == '(':
                    for j in range(i, seq_length):
                        if SequenceTag.is_end_or_null(sequence_tag[i]) or j + 1 < self.seq_length and self.unicode[j + 1] in ('\n', '\t', '\v'):
                            break

                        if self.unicode[j] == ')':
                            hit = True
                            break

                elif self.unicode[i - 1] == ')':
                    for j in range(i - 2, -1, -1):
                        if sequence_tag[j] or LexiconTrait.is_header_or_phrase(self.lexicon_input[j]) or self.unicode[j + 1] in ('\n', '\t', '\v'):
                            break

                        if self.ctype_input[j] == ctype_i:
                            continue

                        if self.unicode[j] == '(':
                            hit = True

                        break

                if not hit:
                    break

                sequence_tag[i - 1] = sequence_tag[i]
                sequence_tag[i] = SequenceTag.sequence_mid.value
                i -= 1
                cnt += 1


            _seq = create_new_seq(i)

            while cnt:
                _seq = increment(_seq)
                cnt -= 1

            return _seq

        def look_ahead(seq, i):
            ctype_i = self.ctype_input[i]
            while i + 1 < seq_length and not sequence_tag[i + 1] and LexiconTrait.ne_header_or_phrase(self.lexicon_input[i + 1]):
                if self.unicode[i + 1] in ('\t', '\v'):
                    break

                if self.unicode[i + 1] == '\n':
                    i += 2
                    lastLine = True
                    j = i
                    while j < self.seq_length:
                        if self.unicode[j] in ('\t', '\v'):
                            break

                        if self.unicode[j] == '\n' or self.ctype_input[j] != ctype_i or sequence_tag[j] or LexiconTrait.is_header_or_phrase(self.lexicon_input[j]):
                            lastLine = False
                            break

                        j += 1

                    if lastLine and j > i:
                        sequence_tag[i - 1] = SequenceTag.sequence_mid.value

                        for _ in range(j - i):
                            sequence_tag[i + 1] = sequence_tag[i]
                            sequence_tag[i] = SequenceTag.sequence_mid.value
                            _seq = increment(seq)
                            assert _seq is seq

                            i += 1
                    else:
                        i -= 2

                    break

                hit = False

                if self.ctype_input[i + 1] == ctype_i:
                    if self.unicode[i + 1].isalpha() and (StyleTag['sup'] & self.style_input[i + 1] or StyleTag['sub'] & self.style_input[i + 1]):
                        for j in range(i + 1, self.seq_length):
                            if not self.unicode[j].isalpha():
                                i = j
                                break

                        codon.pop()
                        return i

                    hit = True

                elif self.unicode[i + 1] == ')':
                    for j in range(i - 1, -1, -1):
                        if SequenceTag.is_end_or_null(sequence_tag[j]):
                            break

                        if self.unicode[j] == '(':
                            if i + 2 < self.seq_length and self.unicode[i + 2].isdigit():
                                sequence_tag[i + 1] = sequence_tag[i]
                                sequence_tag[i] = SequenceTag.sequence_mid.value
                                _seq = increment(seq)
                                i += 1

                            hit = True
                            break

                elif self.unicode[i + 1] == '(':
                    for j in range(i + 2, seq_length):
                        if sequence_tag[j] or LexiconTrait.is_header_or_phrase(self.lexicon_input[j]) or j + 1 < self.seq_length and self.unicode[j + 1] in ('\n', '\t', '\v'):
                            break

                        if self.ctype_input[j] == ctype_i:
                            continue

                        if self.unicode[j] == ')':
                            hit = True

                        break

                if not hit:
                    break
                #try to classify the type of the seq and determine whether to increment the seq.
#                 http://localhost:5000/codon.php?pn=EP0747483B1_imgb0006&mysql=true&threshold=0.8&compare=true
                sequence_tag[i + 1] = sequence_tag[i]
                sequence_tag[i] = SequenceTag.sequence_mid.value
                _seq = increment(seq)
                assert _seq is seq

                i += 1

            return i

        def create_seq_from_start(i):
            if LexiconTrait.is_header_or_phrase(self.lexicon_input[i]):
                stop = i
                while stop + 1 < seq_length:
                    stop += 1
                    if LexiconTrait.ne_header_or_phrase(self.lexicon_input[stop]):
                        break

                start = i

                while start > 0 and LexiconTrait.is_header_or_phrase(self.lexicon_input[start - 1]):
                    start -= 1

                if stop - start > 4:
                    if i + 1 < seq_length:
                        if sequence_tag[i + 1] == SequenceTag.sequence_end.value:
                            sequence_tag[i + 1] = 0
                        else:
                            sequence_tag[i + 1] = SequenceTag.sequence_beg.value
                        sequence_tag[i] = 0
                    return

            return look_behind(i)

        def is_continuous_vertical_tab(i):
            if SequenceTag.is_beg(sequence_tag[i]):
                return

            hit = False
            #looking behind            
            for j in range(i - 1, -1, -1):
                if self.unicode[j] == '\v':
                    hit = True
                    break

                if not sequence_tag[j]:
                    if self.unicode[j - 1: j + 1] == '5′' or self.unicode[j - 2: j + 1] == '5′-':
                        if self.codon_type_from_range(j + 1, i) == 1:
                            hit = 'nucleotide' 
                    elif self.unicode[j] == '(':
                        hit = 'parenthesis'

                    break

                if self.unicode[j] in ('\n', '\t'):
                    break
            else:
                j = 0

            if not hit:
                prev_type = self.codon_type_from_range(j + 1, i) if j + 1 < i else None
                #looking ahead
                j = i + 1
                while j < self.seq_length:
                    if not sequence_tag[j]:
                        if self.unicode[j] == '\v':
                            hit = True
                        break

                    if self.unicode[j] in ('\n', '\t'):
                        break

                    if self.unicode[j] == '\v':
                        hit = True
                        break

                    j += 1

                if j == self.seq_length:
                    hit = True

                if prev_type is not None:
                    next_type = self.codon_type_from_range(i + 1, j) if i + 1 < j else None
                    if next_type is not None:
                        if prev_type != next_type:
                            hit = False

            elif hit == 'nucleotide':
                hit = False
                #looking ahead
                for j in range(i + 1, self.seq_length):
                    if not sequence_tag[j]:
                        if self.unicode[j:j + 3] == '-3′' or self.unicode[j:j + 2] == '3′':
                            if self.codon_type_from_range(i + 1, j) == 1:
                                hit = True
                        break
            elif hit == 'parenthesis':
                type = self.codon_type_from_range(j + 1, i)
                hit = False
                #looking ahead
                for j in range(i + 1, self.seq_length):
                    if not sequence_tag[j]:
                        if self.unicode[j] == ')':
                            if self.codon_type_from_range(i + 1, j) == type:
                                hit = True
                        break
            else:
                type = self.codon_type_from_range(j + 1, i)
                for j in range(i + 1, self.seq_length):
                    if not sequence_tag[j]:
                        if self.codon_type_from_range(i + 1, j) != type:
                            hit = False
                        break

            return hit

        def is_tabular_sequence(seq, index):
            if seq.is_Sequence and seq.is_single_line() or not seq.is_Sequence and seq.are_single_lines():
                for j in range(index, seq_length):
                    if self.unicode[j] in ('\t', '\v'):
                        break

                    if not sequence_tag[j]:
                        return

                    if self.unicode[j] == '\n':
                        return

                col = seq.col
                for row in self.header_rows:
                    if col + 1 < len(self.text[row]):
                        textContent = self.textContent(self.text[row][col]).lower()
                        nextTextContent = self.textContent(self.text[row][col + 1]).lower()
                        if any(name in textContent for name in self.codon_column_names) and \
                        any(name in nextTextContent for name in self.codon_column_names):
                            return False

                return True

        seq = None
        i = 0
        while i < seq_length:
            tag = sequence_tag[i]#self.unicode[i:].startswith('ATG\v')
            if self.unicode[i] == '\v':
                if tag:
                    if not is_continuous_vertical_tab(i):
                        seq = None
                        sequence_tag[i] = 0
                        i += 1
                        continue
                else:
                    if seq is None and is_continuous_vertical_tab(i):
                        if sequence_tag[i - 1] == 3 and i + 1 < seq_length and sequence_tag[i + 1] == 1:
                            tag = sequence_tag[i] = 2
                            seq = codon[-1]
                            sequence_tag[i + 1] = 2

            if self.unicode[i] == '\t':
                seq = None

            elif SequenceTag.is_beg(tag):
                if self.unicode[i] != '\n':
                    assert seq is None
                    if i and (StyleTag['sub'] & self.style_input[i - 1] or StyleTag['sup'] & self.style_input[i - 1]) and self.unicode[i - 1].isalpha() and self.unicode[i].isalpha():
                        for j in range(i + 1, self.seq_length):
                            if self.unicode[j].isalpha():
                                continue
                            else:
                                i = j
                                break
                    else:
                        seq = create_seq_from_start(i)

            elif SequenceTag.is_mid(tag):
                if seq is None:
                    seq = create_seq_from_start(i)

                elif self.unicode[i] in ('\n', '\t', '\v'):
                    ...    
                else:
                    global_type = self.codon_type[i]
                    if self.unicode[i - 1] == '\n' and global_type and seq.seq_length >= 7 and global_type != seq.type and \
                    i + 5 < self.seq_length and \
                    self.codon_type[i + 1] == global_type and \
                    self.codon_type[i + 2] == global_type and \
                    self.codon_type[i + 3] == global_type and \
                    self.codon_type[i + 4] == global_type and \
                    self.codon_type[i + 5] == global_type:
                        #this indicate the beginning of another sequence, but crf failed to detect!
                        seq = create_seq_from_start(i)
                    else:
                        seq = increment(seq)
                        if i + 1 < seq_length and self.unicode[i + 1] == '\t':
                            if sequence_tag[i + 1] == SequenceTag.sequence_mid.value:
                                #this indicates a continuous codon separated by tabs
                                if is_tabular_sequence(seq, i + 2):
                                    i += 1
                                else:
                                    sequence_tag[i + 1] = SequenceTag.sequence_beg.value
                                    seq = None
                            elif sequence_tag[i + 1] == SequenceTag.sequence_end.value:
                                sequence_tag[i + 1] = SequenceTag.null.value
                                seq = None
                            else:
                                seq = None
                        else:
                            if (StyleTag['sub'] & self.style_input[i] or StyleTag['sup'] & self.style_input[i]) and self.unicode[i].isalpha():
                                seq = None
                                for j in range(i + 1, self.seq_length):
                                    if self.unicode[j].isalpha():
                                        continue
                                    else:
                                        i = j
                                        break

                                codon.pop()
                            else:
                                i = look_ahead(seq, i)
                                if not codon or seq is not codon[-1]:
                                    seq = None

            elif SequenceTag.is_end(tag):
                if self.unicode[i] != '\n':
                    if seq is None:
                        seq = create_seq_from_start(i)
                    else:
                        seq = increment(seq)

                        if (StyleTag['sub'] & self.style_input[i] or StyleTag['sup'] & self.style_input[i]) and self.unicode[i].isalpha():
                            codon.pop()
                        else:
                            i = look_ahead(seq, i)

                seq = None
            else:
                seq = None

            i += 1

        delete_indices = []
        for i, seq in enumerate(codon):
            codon[i] = seq.normalize(self)
            if not i:
                continue

            if codon[i] is None:
                delete_indices.append(i)
                continue

            seq_prev = codon[i - 1]
            if seq_prev is None:
                continue

            seq = codon[i]
            if seq_prev.stop != seq.start:
                continue

            if -1 in {*prev_index[seq.start][:2]}:
                if self.optimal_idx_start(seq) == self.optimal_idx_start(seq_prev):
                    seq_prev_original = seq_prev
                    for _ in range(seq.start, seq.stop):
                        seq_prev = seq_prev.increment()

                    if seq_prev_original is not seq_prev:
                        codon[i - 1] = seq_prev
                        codon[i] = None
                    delete_indices.append(i)


        if delete_indices:
            delete_indices.reverse()
            for i in delete_indices:
                del codon[i]

        illegal_cols = set()   
        for row in self.header_rows:
            for col in range(len(self.text[row])):
                textContent = self.textContent(self.text[row][col]).lower()
                for name in self.noncodon_column_names:
                    if name in textContent:
                        illegal_cols.add(col)
                        break

        delete_indices = []
        for i, seq in enumerate(codon): 
            if seq.col in illegal_cols:
                delete_indices.append(i)

        if delete_indices:
            delete_indices.reverse()
            for i in delete_indices:
                del codon[i]

        return codon

    noncodon_column_names = ['smiles', 'comments', 'substitutions']
    codon_column_names = ['probe', 'primer', 'sequence']

    def optimal_idx_start(self, seq):
        id_start_vote = defaultdict(int)
        for pos in range(seq.start, seq.stop):
            index = self.relation_index[pos]
            id_start_vote[index[0]] += self.relation_score[pos][0]

        [*items] = id_start_vote.items()
        items.sort(key=lambda xy: xy[1], reverse=True)

        items = items[:2]
        for i, (index, score) in enumerate(items):
            score /= seq.stop - seq.start
            items[i] = (index, score)
        return items

    def similarity_of_optimal_id_start(self, seq, seq_next):
        seq_result = self.optimal_idx_start(seq)
        seq_next_result = self.optimal_idx_start(seq_next)
        if len(seq_result) == 2:
            [id0, score0], [id1, score1] = seq_result
            if len(seq_next_result) == 2:
                [id0_, score0_], [id1_, score1_] = seq_next_result

                if id0 == id0_:
                    if id1 == id1_:
                        return 1
                    return 1 - abs(score0 - score0_) / max(score0, score0_)
                elif id0 == id1_:
                    prob0 = 1 - abs(score0 - score1_) / max(score0, score1_)
                    if id1 == id0_:
                        prob1 = 1 - abs(score1 - score0_) / max(score1, score0_)
                        return min(prob0, prob1)
                    return 0
                else:
                    return 0

            elif len(seq_next_result) == 1:
                [[id0_, score0_]] = seq_next_result
                if id0 == id0_:
                    return 1 - abs(score0 - score0_) / max(score0, score0_)
                if id1 == id0_:
                    return 1 - abs(score1 - score0_) / max(score1, score0_)
                return 0
            else:
                return 0
        elif len(seq_result) == 1:
            [[id0, score0]] = seq_result
            if len(seq_next_result) == 1:
                [[id0_, score0_]] = seq_next_result
                return 1 if id0 == id0_ else 0
            elif len(seq_next_result) == 2:
                [id0_, score0_], [id1_, score1_] = seq_next_result
                if id0 == id0_:
                    return 1 - abs(score0 - score0_) / max(score0, score0_)
                else:
                    return 0
            else:
                return 0
        else:

            if len(seq_result) == 1:
                [id0, score0] = seq_result  
                [id0_, score0_] = seq_next_result
                return 1 if id0 == id0_ else 0

            [id0, score0], [id1, score1] = seq_next  
            [id0_, score0_], [id1_, score1_] = seq_next_result


            if id0 == id0_:
                if id1 == id1_:
                    return 1
                return 1 - abs(score0 - score0_) / max(score0, score0_)
            else:
                return 0

    def decode_discontinuous_sequence(self, codon):
        next_indices = self.prev_indices_to_next_indices()
#         for last in codon:
#             i = last.stop - 1
#             if next_indices[i]:
#                 print("at index", last.stop - 1, last, "=>", next_indices[last.stop - 1])

        sequences = []
        sort = False
        for last in codon:
            if last.is_Sequence:
                sequences.append(last)
            else:
                for i in range(1, len(last.seq)):
                    last.seq[i - 1].set_next(last.seq[i])

                sequences += last.seq
                sort = True

        if sort:
            sequences.sort(key=lambda seq: (seq.row, seq.col, seq.lineStart, seq.lineStop, seq.offsetStart, seq.offsetStop))

        def process_next_pointer(i):
            next = next_indices[i]
            if not next:
                return i

            index = std.binary_search(sequences, i, lambda seq, i: seq.compareTo(i))
            if index < len(sequences):
                seq = sequences[index]
                assert i < seq.stop #str(seq) == 'GGGCACCTAC'
                if seq.start > i:
                    return i

                if i < seq.stop - 1:
                    i = seq.stop - 1
                    next = next_indices[i]
                    if not next:
                        return i

                if not seq.next:
                    if len(next) > 1:
                        next.sort(key=lambda xy: -xy[1])

                    hit = False
                    possible_next_pointers = []
                    for next_index, score in next:
                        i_next = i + next_index
                        #here i_next is best to be the head of the next sequence, or the confidence will be very small!
                        index_next = std.binary_search(sequences, i_next, lambda seq, i: seq.compareTo(i))
                        if index_next < len(sequences) and index_next > index:
                            seq_next = sequences[index_next]
                            if seq_next.start - i_next > 7:#overshoot
                                return i

                            if (seq_next.seq_length <= 3 or seq.type == seq_next.type) and seq_next.start >= seq.stop:
                                if seq.stop < self.seq_length and self.unicode[seq.stop] == '\v' and seq.col != seq_next.col:
                                    return i

                                if any(tag for tag in self.sequence_tag[seq.stop:seq_next.start if seq_next.offsetStart else seq_next.start - 1]):
                                    continue

                                possible_next_pointers.append((seq_next, next_index))

                                if seq.lineStart == seq_next.lineStart and seq.lineStop == seq_next.lineStop and seq_next.col == seq.col:
                                    if seq.offsetStart == seq_next.offsetStart:
                                        if seq.offsetStop == seq_next.offsetStop:
                                            if seq_next.row == seq.row + 1:
                                                if seq.is_single_line() and seq_next.is_single_line():
                                                    if seq.col and self.is_blank_cell(seq_next.row, seq_next.col - 1) and self.is_digit_cell(seq.row, seq.col - 1) and not self.has_seq_id_in_cell(seq.row, seq.col - 1):
                                                        return i

                                                hit = True
                                            elif seq_next.row == seq.row + 2:
                                                hit = True
                                        elif seq.offsetStop > seq_next.offsetStop:
                                            if seq.prev:
                                                if seq.prev.col == seq.col:
                                                    if seq.prev.row == seq.row - 1 and seq_next.row == seq.row + 1:
                                                        hit = True
                                                    elif seq.prev.row == seq.row - 2 and seq_next.row == seq.row + 2:
                                                        if self.is_blank_cell(seq.row + 1, seq.col) and self.is_blank_cell(seq.row - 1, seq.col):
                                                            hit = True

                                        if not hit and seq_next.row == seq.row + 1:
                                            if seq.is_single_line() and seq_next.is_single_line():
                                                if seq.col and self.is_blank_cell(seq_next.row, seq_next.col - 1) and self.is_digit_cell(seq.row, seq.col - 1) and not self.has_seq_id_in_cell(seq.row, seq.col - 1):
                                                    return i
                                                if seq.type == 1 and seq.endswith("-3'"):
                                                    ...
                                                else:
                                                    hit = True

                                    elif seq_next.row == seq.row:
                                        if self.unicode[seq.stop:seq_next.start] == '-' * (seq_next.start - seq.stop):
                                            hit = True

                                if not hit and self.similarity_of_optimal_id_start(seq, seq_next) < 0.73:
                                    return i

                                if seq.row == seq_next.row and seq.col == seq_next.col:
                                    ...
                                else:
                                    if seq_next.is_Sequence and seq_next.type != 3:
                                        if not self.is_blank_cell(seq_next.row, seq_next.col - 1):
                                            if seq_next.offsetStart:
                                                for j in range(seq_next.start - seq_next.offsetStart, seq_next.start):
                                                    if self.unicode[j].isalpha():
                                                        return i

                                                    if self.unicode[j] == '-':
                                                        return i

                                    if seq.is_Sequence and seq.type != 3:
                                        if not self.is_blank_cell(seq.row, seq.col - 1):
                                            if seq.tail_textContent.endswith('-'):
                                                return i

                                            if seq.offsetStart:
                                                for j in range(seq.start - seq.offsetStart, seq.start):
                                                    if self.unicode[j] == '-':
                                                        return i

                                    index_to_probability = self.decode_prev_long_with_indices(seq_next.start, seq_next.stop)
                                    index, score = index_to_probability[0]
                                    if index >= 0 and score > 0.87:
                                        return i

                                hit = True
                                break

                    if hit:
                        if len(possible_next_pointers) > 1:
                            possible_next_pointers.sort(key=lambda pair: pair[1])

                        seq_next, next_index = possible_next_pointers[0]

                        if seq.prev is None:
                            prev = seq_next.prev
                            if prev is None:
                                if seq.set_next(seq_next):
                                    del sequences[sequences.index(seq_next)]
                            else:
                                while seq.start < prev.start:
                                    if prev.prev is None:
                                        if seq.set_next(prev):
                                            del sequences[sequences.index(prev)]

                                        break
                                    else:
                                        prev = prev.prev
                                else:
                                    next = prev.next
                                    if prev.set_next(seq):
                                        del sequences[sequences.index(seq)]
                                        if prev.set_next(next):
                                            del sequences[sequences.index(next)]
                                    else:
                                        if seq.set_next(next):
                                            del sequences[sequences.index(next)]
                        else:
                            prev = seq_next.prev
                            if prev is None:
                                if seq.set_next(seq_next):
                                    del sequences[sequences.index(seq_next)]
                            else:
                                try:
                                    index = [ptr for ptr, _ in next_indices[seq.prev.stop - 1]].index(seq.start - seq.prev.stop + 1)
                                    _index = [ptr for ptr, _ in next_indices[prev.stop - 1]].index(seq_next.start - prev.stop + 1)
                                except ValueError:
                                    return i

                                if next_indices[seq.prev.stop - 1][index][1] > next_indices[prev.stop - 1][_index][1]:
                                    del prev.next
                                    if seq.set_next(seq_next):
                                        del sequences[sequences.index(seq_next)]


                        return seq.stop - 1
            return i

        i = 0
        while i < self.seq_length:
            i = process_next_pointer(i)
            i += 1

        codon.clear()

        for i, seq in enumerate(sequences):
            if seq.is_used:
                continue

            if seq.next is None:
                codon.append(seq)
                seq.is_used = True
            else:
                seqs = []
                while seq is not None:
                    seqs.append(seq)
                    assert not seq.is_used, f"seq is already used: {seq}"
                    seq.is_used = True
                    seq = seq.next

                codon.append(DiscontinuousSequence(*seqs))

        self.__dict__['next_indices'] = next_indices        
        for seq in codon:
            seq.update_confidence()

    @computed
    def raw_segment_ranges(self):
        start = None
        seqs = []
        for i, tag in enumerate(self.sequence_tag):
            if self.is_end_of_segment[i]:
                if start is None:
                    seqs.append((i, i + 1))
                else:
                    seqs.append((start, i + 1))
                    start = None
            elif start is None and tag in (1, 2) and self.unicode[i] not in ('\t', '\v'):
                start = i

#         print([self.unicode[slice(*args)] for args in seqs])
        assert len(seqs) + 1 == len(self.seq_indices)          
        return seqs

    @computed
    def raw_segment(self):
        return [self.unicode[start:stop] for start, stop in self.raw_segment_ranges]

    def decode_prev_long_with_indices(self, start, stop):
        prev_long_indices, prev_long_score = self.prev_long_indices, self.prev_long_score
        index_to_probability = defaultdict(float)
        for i in range(start, stop):
            for possible_index, prob in zip(prev_long_indices[i], prev_long_score[i]):
                index_to_probability[possible_index] += prob

        index_to_probability = [(index - 1, score / (stop - start)) for index, score in index_to_probability.items()]
        index_to_probability.sort(key=lambda args: args[1], reverse=True)
        return index_to_probability

    def projected_row_header(self, row, col):
        if col:
            start, stop = self.interval_by_cell_coordinates(row, 0)
            #skip headers with codon in it
            if not any(self.sequence_tag[i] for i in range(start, stop)):
                logical_row, logical_col = self.logical_indices(row, 0)
                if not logical_col:
                    text = self.textContent(self.text[row][0]).lower().strip()
                    if text.isdigit():
                        if self.has_seq_id_in_cell(row, 0):
                            return ''
                        return int(text)

                    if not text and all(self.is_blank_cell(row, c) for c in range(col)):
                        start, stop = self.interval_by_cell_coordinates(row, col)
                        seq_start = None
                        for i in range(start, stop):
                            if self.sequence_tag[i]:
                                seq_start = i
                                break

                        if seq_start is not None:
                            seq_stop = None
                            for i in range(seq_start + 1, stop):
                                if not self.sequence_tag[i]:
                                    seq_stop= i
                                    break

                            if seq_stop is not None:
                                type = self.codon_type_from_range(seq_start, seq_stop)
                                if type == 1:
                                    tailHint = self.unicode[seq_stop:stop]
                                    if re.match("\s*-?5[′']", tailHint):
                                        return "-5'"
                                    elif re.match("\s*-?3[′']", tailHint):
                                        return "-3'"

                    if any(LexiconTrait.is_header(self.lexicon_input[i]) for i in range(start, stop)):
                        return 'SEQ ID NO'

                    return text
#                 http://localhost/label/codon.php?pn=EP20180508NWA1$0356_2-tabl0006~0&mysql=true&lang=en
            return ''

        if len(self.text[row]) == 2:
            text = self.textContent(self.text[row][1])
            if text.isdigit():
                return -int(text)


        if len(self.text[row]) == 1:
            start, stop = self.interval_by_cell_coordinates(row, col)
            seq_start = None
            for i in range(start, stop):
                if self.sequence_tag[i]:
                    seq_start = i
                    break

            if seq_start is not None:
                seq_stop = None
                for i in range(seq_start + 1, stop):
                    if not self.sequence_tag[i]:
                        seq_stop= i
                        break

                if seq_stop is not None:
                    type = self.codon_type_from_range(seq_start, seq_stop)
                    if type == 1:
                        tailHint = self.unicode[seq_stop:stop]
                        if re.match("\s*-?5[′']", tailHint):
                            return "-5'"
                        elif re.match("\s*-?3[′']", tailHint):
                            return "-3'"

        return ''
    def adjust_both_ends(self, sequences, prevIndex, nextIndex, row, col, _row, _col):
        if sequences[nextIndex].need_adjust_start():
            sequences[nextIndex] = sequences[nextIndex].adjust_start()
        else:
            for j in range(nextIndex - 1, prevIndex, -1):
                if sequences[j].is_Sequence and sequences[j].row == row and sequences[j].col == col or \
                    not sequences[j].is_Sequence and sequences[j].rowStop == sequences[j].rowStart + 1 and sequences[j].rowStart == row and len({s.col for s in sequences[j].seq}) == 1 and sequences[j].col == col:
                        sequences[j].set_next(sequences[nextIndex])
                        nextIndex = j

        for j in range(prevIndex + 1, nextIndex):
            if sequences[j].is_Sequence and sequences[j].row == _row and sequences[j].col == _col or \
            not sequences[j].is_Sequence and sequences[j].rowStop == sequences[j].rowStart + 1 and sequences[j].rowStart == _row and len({s.col for s in sequences[j].seq}) == 1 and sequences[j].col == _col: 
                    sequences[prevIndex].set_next(sequences[j])
                    prevIndex = j

        i = nextIndex
        for j in range(nextIndex + 1, len(sequences)):
            if sequences[j].row > row:
                break

            if sequences[j].row < row:
                print("impossible to occur!")
                continue

            if sequences[j].col > col:
                break

            if sequences[j].col < col:
                print("impossible to occur!")
                break

            if sequences[j].is_Sequence and sequences[j].row == row and sequences[j].col == col or \
                not sequences[j].is_Sequence and sequences[j].rowStop == sequences[j].rowStart + 1 and sequences[j].rowStart == row and len({s.col for s in sequences[j].seq}) == 1 and sequences[j].col == col:
                    for t in range(sequences[i].stop, sequences[j].start):
                        if self.unicode[t].isalpha():
                            sequences[j] = sequences[j].adjust_start(offset=sequences[j].start - t)
                            break

                    sequences[i].set_next(sequences[j])
                    i = j

        if sequences[nextIndex].need_adjust_stop():
            sequences[nextIndex] = sequences[nextIndex].adjust_stop()

        if sequences[prevIndex].need_adjust_start():
            sequences[prevIndex] = sequences[prevIndex].adjust_start()
        else:
            i = prevIndex
            for j in range(prevIndex - 1, -1, -1):
                if sequences[j].row < _row:
                    break

                if sequences[j].is_Sequence and sequences[j].row == _row and sequences[j].col == _col or \
                    not sequences[j].is_Sequence and sequences[j].rowStop == sequences[j].rowStart + 1 and sequences[j].rowStart == _row and len({s.col for s in sequences[j].seq}) == 1 and sequences[j].col == _col:
                        sequences[j].set_next(sequences[i])
                        i = j

        if not sequences[prevIndex].is_Sequence:
            seq = sequences[prevIndex].seq
            hit = False
            for i in range(1, len(seq)):
                for t in range(seq[i - 1].stop, seq[i].start):
                    if self.unicode[t].isalpha():
                        seq[i] = seq[i].adjust_start(offset=seq[i].start - t)
                        hit = True
                        break
            if hit:
                sequences[prevIndex].seq = DiscontinuousSequence(*seq).seq

        if sequences[prevIndex].need_adjust_stop():
            sequences[prevIndex] = sequences[prevIndex].adjust_stop()

        return prevIndex, nextIndex

    def decode_long_discontinuous_sequence(self, codon):
        sequences = [*codon]

        for seq in sequences:
            seq.is_used = None

        codon.clear()

        for index in range(len(self.raw_segment_ranges) - 1, -1, -1):
            start, stop = self.raw_segment_ranges[index]

            nextIndex = std.binary_search(sequences, (start, stop), lambda seq, range: seq.compareToRange(range))
            if nextIndex >= len(sequences):
                continue

            index_to_probability = self.decode_prev_long_with_indices(start, stop)

            row, col = self.physical_index_inputs[start][:2]

            type = sequences[nextIndex].type #self.unicode[start:stop].startswith('AACTTACTTCTGACA')
            if sequences[nextIndex].seq_length_alpha < 6:
                type = None

            def search_valid_index(i=0):
                penalty = 1
                for i in range(i, len(index_to_probability)):
                    _index, score = index_to_probability[i]
                    if _index < 0:
                        if nextIndex < len(sequences) and not sequences[nextIndex].is_Sequence and sequences[nextIndex].seq[0].start != start:
                            break
                        continue

                    _start, _stop = self.raw_segment_ranges[_index]
                    if _start >= start:
                        break

                    _row, _col = self.physical_index_inputs[_start][:2]
                    if row == _row:
                        penalty *= 0.8
                        continue

                    _type = self.codon_type_from_range(_start, _stop)
                    if type is not None and _type != type:
                        penalty *= 0.8
                        continue

                    if col == _col:
                        return penalty, score, _index, _start, _stop, _row, _col

            args = search_valid_index()
            if not args:
                continue

            penalty, score, _index, _start, _stop, _row, _col = args
            score *= penalty

            header = self.projected_row_header(row, col)
            _header = self.projected_row_header(_row, _col)

            prevIndex = None
            hit = False
            if nextIndex is None:
                nextIndex = std.binary_search(sequences, (start, stop), lambda seq, range: seq.compareToRange(range))

            if nextIndex < len(sequences):
                if sequences[nextIndex].is_Sequence or \
                len({s.row for s in sequences[nextIndex].seq}) == 1 or \
                sequences[nextIndex].next is None and len({s.col for s in sequences[nextIndex].seq}) == 1:
                    if header:
                        if header == _header and not isinstance(header, int):
                            if self.has_seq_id_in_row(row) and self.has_seq_id_in_row(_row) or \
                            header in ("-3'", "-5'") or \
                            all(self.is_blank_cell(r, col) for r in range(_row + 1, row)) or \
                            self.has_seq_id_header_in_cell(row, col) and self.has_seq_id_header_in_cell(_row, _col) or \
                            self.has_seq_id_header_in_cell(row + 1, col) and self.has_seq_id_header_in_cell(_row + 1, _col):
                                continue

                            hit = True
                            adjust = False 
                            for r in range(row - 1, _row, -1):
                                if self.textContent(self.text[r][0]).lower().strip() == header:
                                    _row = r
                                    adjust = True
                                    break

                            if adjust:
                                for i in range(index - 1, -1, -1):
                                    row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                    if row_inspected < _row:
                                        hit = False
                                        break

                                    if row_inspected > _row:
                                        continue

                                    if col_inspected != col:
                                        continue

                                    _index = i
                                    _start, _stop = self.raw_segment_ranges[_index]
                                    break

                            if hit:
                                prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                if prevIndex + 1 < nextIndex:
                                    if sequences[nextIndex].is_Sequence and sequences[nextIndex].offsetStart:
                                        sub_start = sequences[nextIndex].start - sequences[nextIndex].offsetStart
                                        sub_stop = sequences[nextIndex].start
                                        seq_tags = [self.sequence_tag[j] for j in range(sub_start, sub_stop)]
                                        if all(not tag for tag in seq_tags):
                                            if any(self.unicode[j].isalpha() for j in range(sub_start, sub_stop)):
                                                sequences[nextIndex] = sequences[nextIndex].adjust_start()

                                        else:
                                            if seq_tags.count(1) == seq_tags.count(3) == 1:
                                                sub_start, sub_stop = sub_start + seq_tags.index(1), sub_start + seq_tags.index(3) + 1
                                                midIndex = std.binary_search(sequences, (sub_start, sub_stop), lambda seq, range: seq.compareToRange(range))
                                                sequences[midIndex].set_next(sequences[nextIndex])
                                                nextIndex = midIndex

                                    else:                                
                                        if not sequences[nextIndex].is_Sequence and len({s.row for s in sequences[nextIndex].seq}) > 1 or \
                                        not sequences[prevIndex].is_Sequence and len({s.row for s in sequences[prevIndex].seq}) > 1:
                                            hit = False
                                        else:
                                            if sequences[nextIndex].col == 2 and self.is_digit_cell(sequences[nextIndex].row, 1) and self.is_digit_cell(sequences[prevIndex].row, 1):
                                                header_next = int(self.textContent(self.text[sequences[nextIndex].row][1]))
                                                header_prev = int(self.textContent(self.text[sequences[prevIndex].row][1]))
                                                if header_prev > header_next + 1:
                                                    if header_prev - header_next == self.seq_length_from_cell(sequences[prevIndex].row, sequences[prevIndex].col):
                                                        ...
                                                    else:
                                                        hit = False

                                            if sequences[prevIndex].col != sequences[nextIndex].col:
                                                hit = False

                                            if hit:
                                                prevIndex, nextIndex = self.adjust_both_ends(sequences, prevIndex, nextIndex, row, col, _row, _col)
                                else:
                                    hit = False

                        elif isinstance(header, int) and isinstance(_header, int):
                            delta_header = header - _header
                            delta_offset = sum(self.unicode[pos].isalpha() for pos in (range(start, stop) if header < 0 else range(_start, _stop)))
                            if not delta_offset:
                                ...
                            elif delta_header == delta_offset:
                                if row - _row <= 8:
                                    hit = True
                            elif abs(delta_header - delta_offset) == 1:
                                prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                if sequences[nextIndex].col == sequences[prevIndex].col:
                                    if sequences[nextIndex].next:
                                        prevRow = sequences[prevIndex].row if sequences[prevIndex].is_Sequence else sequences[prevIndex].seq[-1].row
                                        if sequences[nextIndex].next.row + prevRow == 2 * sequences[nextIndex].row: 
                                            hit = True
                                    else:
                                        if row - _row <= 8:
                                            if self.has_seq_id_in_row(sequences[prevIndex].row) or self.has_seq_id_in_row(sequences[nextIndex].row):
                                                ...
                                            else:
                                                hit = True
                            elif delta_header == -delta_offset:
                                hit = True
                            else:
                                prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                if sequences[nextIndex].col == sequences[prevIndex].col:
                                    _header = str(header - len(str(sequences[nextIndex])))

                                    for r in range(row - 1, _row, -1):
                                        if self.textContent(self.text[r][0]).lower().strip() == _header:
                                            _row = r
                                            hit = True
                                            break

                                    if hit:
                                        if row - _row <= 8:
                                            for i in range(index - 1, -1, -1):
                                                row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                                if row_inspected < _row:
                                                    break

                                                if row_inspected > _row:
                                                    continue

                                                if col_inspected != col:
                                                    continue

                                                _index = i
                                                _start, _stop = self.raw_segment_ranges[_index]
                                                prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                                break
                                        else:
                                            hit = False
                        elif header == "-5'":
                            prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                            if nextIndex == prevIndex + 2 and sequences[prevIndex].row < row - 1:
                                midIndex = prevIndex + 1
                                mid_header = self.projected_row_header(sequences[midIndex].row, sequences[midIndex].col)
                                if mid_header == "-3'":
                                    sequences[midIndex].nucleotide_3 = True
                                    sequences[nextIndex].nucleotide_5 = True
                                    sequences[prevIndex].nucleotide_5 = True
                                    hit = True
                            else:
                                nucleotide_3_index = None
                                for i in range(nextIndex - 1, -1, -1):
                                    if nucleotide_3_index is None:
                                        mid_header = self.projected_row_header(sequences[i].row, sequences[i].col)
                                        if mid_header == "-3'":
                                            nucleotide_3_index = i
                                            continue
                                    elif sequences[i].row < sequences[nucleotide_3_index].row:
                                        prevIndex = i
                                        hit = True
                                        sequences[prevIndex].nucleotide_5 = True
                                        break

                        elif header == "-3'":
                            prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                            if nextIndex == prevIndex + 2 and sequences[prevIndex].row < row - 1:
                                midIndex = prevIndex + 1
                                if sequences[midIndex].nucleotide_5:
                                    if not sequences[nextIndex].nucleotide_3:
                                        sequences[nextIndex].nucleotide_3 = True

                                    sequences[prevIndex].nucleotide_3 = True
                                    hit = True

                            else:
                                nucleotide_5_index = None
                                for i in range(nextIndex - 1, -1, -1):
                                    if nucleotide_5_index is None:
                                        if sequences[i].nucleotide_5:
                                            nucleotide_5_index = i
                                            continue
                                    elif sequences[i].row < sequences[nucleotide_5_index].row:
                                        prevIndex = i
                                        hit = True
                                        sequences[prevIndex].nucleotide_3 = True
                                        break

                        elif not isinstance(header, int):
                            for r in range(row - 1, _row, -1):
                                if self.projected_row_header(r, col) == header:
                                    _row = r
                                    hit = True
                                    break

                            if hit:
                                for i in range(index - 1, -1, -1):
                                    row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                    if row_inspected < _row:
                                        hit = False
                                        break

                                    if row_inspected > _row:
                                        continue

                                    if col_inspected != col:
                                        continue

                                    _index = i
                                    _start, _stop = self.raw_segment_ranges[_index]
                                    prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                    if prevIndex + 1 < nextIndex:
                                        ...
                                    else:
                                        hit = False
                                    break
                            else:
                                if isinstance(header, int):
                                    if isinstance(_header, int):
                                        similaritySeq = int(header == _header)
                                    else:
                                        similaritySeq = 0
                                elif isinstance(_header, int) or _header == 'SEQ ID NO':
                                    similaritySeq = 0
                                else:
                                    digits = re.sub(r'\D+', '', header)
                                    _digits = re.sub(r'\D+', '', _header)
                                    if digits != _digits:
                                        similaritySeq = 0
                                    else:
                                        similaritySeq = 1 - Levenshtein.distance(header, _header) / max(len(header), len(_header))

                                if similaritySeq >= 0.8:
                                    score *= similaritySeq

                                    adjust = False 
                                    for r in range(row - 1, _row, -1):
                                        if self.textContent(self.text[r][0]).lower().strip() == header:
                                            _row = r
                                            adjust = True
                                            break

                                    if adjust:
                                        for i in range(index - 1, -1, -1):
                                            row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]

                                            if row_inspected < _row:
                                                break

                                            if row_inspected > _row:
                                                continue

                                            if col_inspected != col:
                                                continue

                                            _index = i
                                            _start, _stop = self.raw_segment_ranges[_index]
                                            prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                            if prevIndex + 1 < nextIndex:
                                                ...
                                            else:
                                                adjust = False

                                            break

                                    if prevIndex is None:
                                        prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))

                                    if sequences[nextIndex].col == sequences[prevIndex].col:
                                        if adjust:
                                            if sequences[nextIndex].next:
                                                if sequences[nextIndex].next.row + sequences[prevIndex].row == 2 * sequences[nextIndex].row: 
                                                    hit = True
                                            else:
                                                hit = True
                                        else:
                                            if sequences[nextIndex].col == 2 and self.is_digit_cell(sequences[nextIndex].row, 1) and self.is_digit_cell(sequences[prevIndex].row, 1):
                                                header_next = int(self.textContent(self.text[sequences[nextIndex].row][1]))
                                                header_prev = int(self.textContent(self.text[sequences[prevIndex].row][1]))
                                                delta_header = header_next - header_prev
                                                delta_offset = self.seq_length_from_cell(sequences[prevIndex].row, sequences[prevIndex].col)
                                                if not delta_offset:
                                                    ...
                                                elif delta_header == delta_offset:
                                                    hit = True
                                                elif abs(delta_header - delta_offset) == 1:
                                                    if sequences[nextIndex].col == sequences[prevIndex].col:
                                                        if sequences[nextIndex].next:
                                                            prevRow = sequences[prevIndex].row if sequences[prevIndex].is_Sequence else sequences[prevIndex].seq[-1].row
                                                            if sequences[nextIndex].next.row + prevRow == 2 * sequences[nextIndex].row: 
                                                                hit = True
                                                        else:
                                                            if row - _row <= 8:
                                                                if self.has_seq_id_in_row(sequences[prevIndex].row) or self.has_seq_id_in_row(sequences[nextIndex].row):
                                                                    ...
                                                                else:
                                                                    hit = True

                                else:
                                    prevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]
                                    if sequences[prevIndex].row + 1 == sequences[nextIndex].row:
                                        if sequences[prevIndex].col == sequences[nextIndex].col:
                                            if len(self.text[_row]) > 3 and self.header_rows and self.is_blank_cell(row, col - 1):
                                                if len(self.text[row][col]) == 1 and len(self.text[_row][_col]) == 1:
                                                    if prevIndex + 1 < nextIndex:
                                                        hit = True

                                    elif sequences[nextIndex].next:
                                        deltaRow = sequences[nextIndex].next.row - sequences[nextIndex].row
                                        if deltaRow > 2:
                                            if sequences[nextIndex].row - sequences[prevIndex].row == deltaRow:
                                                if not _header and isinstance(header, int):                                                    
                                                    delta_header = header - 1
                                                    delta_offset = self.seq_length_from_cell(sequences[prevIndex].row, sequences[prevIndex].col)
                                                    if not delta_offset:
                                                        ...
                                                    elif delta_header == delta_offset:
                                                        hit = True

                                            elif not isinstance(header, int):
                                                args = search_valid_index([args[0] for args in index_to_probability].index(_index) + 1)
                                                if args:
                                                    _penalty, score, _index, _start, _stop, _row, _col = args
                                                    score *= penalty * _penalty
                                                    __header = self.projected_row_header(_row, _col)
                                                    if header == __header:
                                                        hit = True
                                                        newPrevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]
                                                        if sequences[prevIndex].row - sequences[newPrevIndex].row == sequences[nextIndex].row - sequences[prevIndex].row == deltaRow:
                                                            ...
                                                        else:
                                                            prevIndex = newPrevIndex
                                                    elif _header == __header:                                                
                                                        newPrevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]
                                                        if sequences[prevIndex].row - sequences[newPrevIndex].row == sequences[nextIndex].row - sequences[prevIndex].row == deltaRow:
                                                            hit = True
                                                        else:
                                                            prevIndex = newPrevIndex

                                    if not hit and not self.has_seq_id_in_row(row) and not self.has_other_columns():
                                        if sequences[nextIndex].col == 2 and self.is_digit_cell(sequences[nextIndex].row, 1) and self.is_digit_cell(sequences[prevIndex].row, 1):
                                            header_next = int(self.textContent(self.text[sequences[nextIndex].row][1]))
                                            header_prev = int(self.textContent(self.text[sequences[prevIndex].row][1]))
                                            if header_next - header_prev == self.seq_length_from_cell(sequences[prevIndex].row, sequences[prevIndex].col):
                                                hit = True

                                        if not hit:
                                            while not hit:
                                                args = search_valid_index([args[0] for args in index_to_probability].index(_index) + 1)
                                                if not args:
                                                    break

                                                _penalty, score, _index, _start, _stop, _row, _col = args
                                                score *= penalty * _penalty
                                                __header = self.projected_row_header(_row, _col)

                                                if isinstance(header, int):
                                                    if isinstance(__header, int):
                                                        delta_header = header - __header
                                                        delta_offset = sum(self.unicode[pos].isalpha() for pos in range(_start, _stop))
                                                        if not delta_offset:
                                                            ...
                                                        elif delta_header == delta_offset:
                                                            hit = True
                                                            prevIndex = None
                                                else:
                                                    if header == __header:
                                                        hit = True
                                                        prevIndex = None

                                            if hit:
                                                adjust = False
                                                for r in range(row - 1, _row, -1):
                                                    if not isinstance(header, int) and self.projected_row_header(r, col) == header:
                                                        _row = r
                                                        adjust = True
                                                        break

                                                if adjust:
                                                    for i in range(index - 1, -1, -1):
                                                        row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                                        if row_inspected < _row:
                                                            hit = False
                                                            break

                                                        if row_inspected > _row:
                                                            continue

                                                        if col_inspected != col:
                                                            continue

                                                        _index = i
                                                        _start, _stop = self.raw_segment_ranges[_index]
                                                        prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                                        if prevIndex + 1 < nextIndex:
                                                            hit = True
                                                        else:
                                                            hit = False
                                                        break
                                                else:
                                                    if prevIndex is None:
                                                        prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))

                                            elif not isinstance(header, int):
                                                if _header == 'SEQ ID NO':
                                                    continue

                                                adjust = False
                                                for r in range(row - 1, -1, -1):
                                                    if self.projected_row_header(r, col) == header:
                                                        _row = r
                                                        adjust = True
                                                        break

                                                if adjust:
                                                    if any(self.has_seq_id_header_in_cell(r, 0) for r in range(_row + 1, row)) and _row < row - 1:
                                                        continue

                                                    for i in range(index - 1, -1, -1):
                                                        row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                                        if row_inspected < _row:
                                                            hit = False
                                                            break

                                                        if row_inspected > _row:
                                                            continue

                                                        if col_inspected != col:
                                                            continue

                                                        _index = i
                                                        _start, _stop = self.raw_segment_ranges[_index]
                                                        prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                                        if prevIndex + 1 < nextIndex:
                                                            hit = True
                                                        else:
                                                            hit = False
                                                        break

                                        if hit:
                                            prevIndex, nextIndex = self.adjust_both_ends(sequences, prevIndex, nextIndex, row, col, _row, _col)
                        elif _header:
                            ...
                        elif header > 0:
                            delta_header = header - 1
                            delta_offset = sum(self.unicode[pos].isalpha() for pos in range(_start, _stop))
                            if not delta_offset:
                                ...
                            elif delta_header == delta_offset:
                                if self.has_seq_id_in_row(sequences[nextIndex].row) or self.has_seq_id_in_row(sequences[prevIndex].row):
                                    ...
                                elif row - _row <= 8:
                                    hit = True

                    elif _header:
                        #A discontinuous sequence hint by a left row header:

                        if isinstance(_header, int):
                            if _row + 1 < row:
                                _row += 1
                                header = self.projected_row_header(row - 1, col)                                
                                if isinstance(header, int):
                                    delta_header = header - _header
                                    delta_offset = self.seq_length_from_cell(_row - 1, col)
                                    if not delta_offset:
                                        ...
                                    elif delta_header == delta_offset:
                                        hit = True
                                    elif abs(delta_header - delta_offset) == 1:
                                        hit = True
                                    elif delta_header == -delta_offset:
                                        hit = True

                                if hit:
                                    for i in range(index - 1, -1, -1):
                                        row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                        if row_inspected < _row:
                                            hit = False
                                            break

                                        if row_inspected > _row:
                                            continue

                                        if col_inspected != col:
                                            continue

                                        _index = i
                                        _start, _stop = self.raw_segment_ranges[_index]
                                        prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                        if prevIndex + 1 < nextIndex:
                                            hit = True
                                        else:
                                            hit = False
                                        break
                            else:
                                prevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]

                                if sequences[prevIndex].is_Sequence and sequences[nextIndex].is_Sequence:
                                    if sequences[prevIndex].row + 1 == sequences[nextIndex].row:
                                        if sequences[prevIndex].type == sequences[nextIndex].type:
                                            if self.similarity_of_optimal_id_start(sequences[nextIndex], sequences[prevIndex]) >= 0.73:
                                                if self.has_seq_id_in_row(row) and self.has_seq_id_in_row(_row):
                                                    ...
                                                else:
                                                    hit = True
                                        elif sequences[prevIndex].type == 1 and sequences[nextIndex].seq_length_alpha < 6 and re.fullmatch('[acgt]+', sequences[nextIndex].textSelectedJoined, re.IGNORECASE):
                                            hit = True

                        else:
                            prevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]
                            if sequences[prevIndex].is_Sequence and sequences[nextIndex].is_Sequence:
                                if sequences[prevIndex].row + 1 == sequences[nextIndex].row:
                                    if sequences[prevIndex].type == sequences[nextIndex].type:
                                        if self.similarity_of_optimal_id_start(sequences[nextIndex], sequences[prevIndex]) >= 0.73:
                                            if self.has_seq_id_in_row(row) and self.has_seq_id_in_row(_row):
                                                ...
                                            else:
                                                hit = True
                                    elif sequences[prevIndex].type == 1 and sequences[nextIndex].seq_length_alpha < 6 and re.fullmatch('[acgt]+', sequences[nextIndex].textSelectedJoined, re.IGNORECASE):
                                        hit = True

                                elif sequences[prevIndex].row + 2 == sequences[nextIndex].row:
                                    if sequences[prevIndex].type == sequences[nextIndex].type:
                                        _row += 1
                                        for i in range(index - 1, -1, -1):
                                            row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                            if row_inspected < _row:
                                                hit = False
                                                break

                                            if row_inspected > _row:
                                                continue

                                            if col_inspected != _col:
                                                continue

                                            _index = i
                                            _start, _stop = self.raw_segment_ranges[_index]
                                            prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                            if prevIndex + 1 < nextIndex:
                                                hit = True
                                            else:
                                                hit = False
                                            break
                                else:
                                    _row = row - 1
                                    if len(self.text[_row]) > 3 and self.header_rows and self.is_blank_cell(row, col - 1):
                                        for i in range(index - 1, -1, -1):
                                            row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                            if row_inspected < _row:
                                                hit = False
                                                break

                                            if row_inspected > _row:
                                                continue

                                            if col_inspected != _col:
                                                continue

                                            _index = i
                                            _start, _stop = self.raw_segment_ranges[_index]
                                            prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                            if prevIndex + 1 < nextIndex:
                                                hit = True
                                            else:
                                                hit = False
                                            break


                    elif sequences[nextIndex].nucleotide_5:
                        prevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]
                        if nextIndex == prevIndex + 2:
                            midIndex = prevIndex + 1
                            if sequences[midIndex].nucleotide_3:
                                hit = True
                                sequences[prevIndex].nucleotide_5 = True
                        else:
                            for i in range(nextIndex - 2, -1, -1):
                                if sequences[i].nucleotide_3:
                                    continue

                                prevIndex = i
                                hit = True
                                sequences[prevIndex].nucleotide_5 = True
                                break

                    elif sequences[nextIndex].nucleotide_3:
                        prevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]
                        if nextIndex == prevIndex + 2:
                            midIndex = prevIndex + 1
                            if sequences[midIndex].nucleotide_5:
                                hit = True
                                sequences[prevIndex].nucleotide_3 = True
                        else:
                            for i in range(nextIndex - 2, -1, -1):
                                if sequences[i].nucleotide_5:
                                    continue

                                prevIndex = i
                                hit = True
                                sequences[prevIndex].nucleotide_3 = True
                                break

                    else:
                        prevIndex = std.equal_range(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))[0]
                        if sequences[prevIndex].col == sequences[nextIndex].col:
                            delta_row = sequences[nextIndex].row - sequences[prevIndex].row
                            if delta_row == 1:
                                if len(self.text[row][col]) == 1 and len(self.text[_row][_col]) == 1:
                                    if sequences[prevIndex].type == sequences[nextIndex].type:
                                        if sequences[nextIndex].next and sequences[nextIndex].next.row == row + 1 and sequences[nextIndex].seq_length == sequences[prevIndex].seq_length == sequences[nextIndex].next.seq_length:
                                            hit = True
                                        elif self.similarity_of_optimal_id_start(sequences[prevIndex], sequences[nextIndex]) >= 0.6:
                                            if self.has_seq_id_in_row(row) and self.has_seq_id_in_row(_row):
                                                ...
                                            else:
                                                hit = True

                            elif delta_row == 2:
                                if row >= 1 and _row >= 1:
                                    header = self.projected_row_header(row - 1, col)                                
                                    _header = self.projected_row_header(_row - 1, _col)

                                    if isinstance(header, int) and isinstance(_header, int):
                                        delta_header = header - _header
                                        delta_offset = self.seq_length_from_cell(_row - 1, col)
                                        if not delta_offset:
                                            ...
                                        elif delta_header == delta_offset:
                                            hit = True
                                        elif abs(delta_header - delta_offset) == 1:
                                            hit = True
                                        elif delta_header == -delta_offset:
                                            hit = True

                                if not hit and row + 1 < len(self.text) and _row + 1 < len(self.text):
                                    header = self.projected_row_header(row + 1, col)                                
                                    _header = self.projected_row_header(_row + 1, _col)

                                    if isinstance(header, int) and isinstance(_header, int):
                                        delta_header = header - _header
                                        delta_offset = self.seq_length_from_cell(_row + 1, col)
                                        if not delta_offset:
                                            ...
                                        elif delta_header == delta_offset:
                                            hit = True
                                        elif abs(delta_header - delta_offset) == 1:
                                            hit = True
                                        elif delta_header == -delta_offset:
                                            hit = True


                            elif delta_row == 3:
                                if row >= 1 and _row >= 1:
                                    header = self.projected_row_header(row - 1, col)                                
                                    _header = self.projected_row_header(_row - 1, _col)

                                    if isinstance(header, int) and isinstance(_header, int):
                                        delta_header = header - _header
                                        delta_offset = self.seq_length_from_cell(row - 1 if header < 0 else _row - 1, col)
                                        if not delta_offset:
                                            ...
                                        elif delta_header == delta_offset:
                                            hit = True
                                        elif abs(delta_header - delta_offset) == 1:
                                            hit = True
                                        elif delta_header == -delta_offset:
                                            hit = True

                                    elif not _header:
                                        if not header:
                                            prev_type = self.codon_type_from_cell(row - 1, col)
                                            if prev_type and self.codon_type_from_cell(_row - 1, col) == prev_type:
                                                if sequences[nextIndex].type == sequences[prevIndex].type != prev_type:
                                                    if row + 1 < len(self.text) and self.is_digit_cell(row + 1, col) and self.is_digit_cell(_row + 1, col) or \
                                                    self.is_digit_cell(row - 2, col) and _row >= 2 and self.is_digit_cell(_row - 2, col):
                                                        hit = True

                                            if not hit:
                                                next_type = self.codon_type_from_cell(row + 1, col)
                                                if next_type and self.codon_type_from_cell(_row + 1, col) == next_type:
                                                    if sequences[nextIndex].type == sequences[prevIndex].type != prev_type:
                                                        if self.is_digit_cell(row - 1, col) and _row >= 1 and self.is_digit_cell(_row - 1, col):
                                                            hit = True
                                        elif header == "-3'":
                                            sequences[prevIndex].nucleotide_5 = True
                                            sequences[nextIndex].nucleotide_5 = True
                                            hit = True


                            elif delta_row == 4:
                                for j in range(1, 3):
                                    if row >= j and _row >= j:
                                        header = self.projected_row_header(row - j, col)                                
                                        _header = self.projected_row_header(_row - j, _col)

                                        if isinstance(header, int) and isinstance(_header, int):
                                            delta_header = header - _header
                                            delta_offset = self.seq_length_from_cell(_row - j, col)
                                            if not delta_offset:
                                                ...
                                            elif delta_header == delta_offset:
                                                hit = True
                                            elif abs(delta_header - delta_offset) == 1:
                                                hit = True
                                            elif delta_header == -delta_offset:
                                                hit = True

                                            if hit:
                                                break

                                if not hit and row + 2 < len(self.text) and _row + 2 < len(self.text):
                                    if self.is_blank_cell(row + 1, col) and self.is_blank_cell(_row + 1, col):
                                        header = self.projected_row_header(row + 2, col)
                                        _header = self.projected_row_header(_row + 2, _col)

                                        if isinstance(header, int) and isinstance(_header, int):
                                            delta_header = header - _header
                                            delta_offset = self.seq_length_from_cell(_row + 2, col)
                                            if not delta_offset:
                                                ...
                                            elif delta_header == delta_offset:
                                                hit = True
                                            elif abs(delta_header - delta_offset) == 1:
                                                hit = True
                                            elif delta_header == -delta_offset:
                                                hit = True

                                if not hit:
                                    _row = row - 1
                                    if len(self.text[_row]) > 3 and self.header_rows and self.is_blank_cell(row, col - 1):
                                        for i in range(index - 1, -1, -1):
                                            row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                            if row_inspected < _row:
                                                hit = False
                                                break

                                            if row_inspected > _row:
                                                continue

                                            if col_inspected != _col:
                                                continue

                                            _index = i
                                            _start, _stop = self.raw_segment_ranges[_index]
                                            prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                            if prevIndex + 1 < nextIndex:
                                                hit = True
                                            else:
                                                hit = False
                                            break                                        

                            else:
                                indexOfLikeTerm = None
                                for j in range(nextIndex - 1, prevIndex, -1):
                                    if sequences[j].type == sequences[nextIndex].type and sequences[j].row < row:
                                        indexOfLikeTerm = j
                                        break

                                if indexOfLikeTerm is not None:
                                    prevIndex = indexOfLikeTerm
                                    _row = sequences[prevIndex].row
                                    _col = sequences[prevIndex].col
                                    _header = self.projected_row_header(_row, _col)
                                    if not _header:
                                        for j in range(1, 3):
                                            if row >= j and _row >= j:
                                                header = self.projected_row_header(row - j, col)                                
                                                _header = self.projected_row_header(_row - j, _col)

                                                if isinstance(header, int) and isinstance(_header, int):
                                                    delta_header = header - _header
                                                    delta_offset = self.seq_length_from_cell(_row - j, col)
                                                    if not delta_offset:
                                                        ...
                                                    elif delta_header == delta_offset:
                                                        hit = True
                                                    elif abs(delta_header - delta_offset) == 1:
                                                        hit = True
                                                    elif delta_header == -delta_offset:
                                                        hit = True

                                                    if hit:
                                                        break

                                        if not hit and row + 2 < len(self.text) and _row + 2 < len(self.text):
                                            if self.is_blank_cell(row + 1, col) and self.is_blank_cell(_row + 1, col):
                                                header = self.projected_row_header(row + 2, col)
                                                _header = self.projected_row_header(_row + 2, _col)

                                                if isinstance(header, int) and isinstance(_header, int):
                                                    delta_header = header - _header
                                                    delta_offset = self.seq_length_from_cell(_row + 2, col)
                                                    if not delta_offset:
                                                        ...
                                                    elif delta_header == delta_offset:
                                                        hit = True
                                                    elif abs(delta_header - delta_offset) == 1:
                                                        hit = True
                                                    elif delta_header == -delta_offset:
                                                        hit = True

                                        if not hit:
                                            _row = row - 1
                                            if len(self.text[_row]) > 3 and self.header_rows and self.is_blank_cell(row, col - 1):
                                                for i in range(index - 1, -1, -1):
                                                    row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                                    if row_inspected < _row:
                                                        hit = False
                                                        break

                                                    if row_inspected > _row:
                                                        continue

                                                    if col_inspected != _col:
                                                        continue

                                                    _index = i
                                                    _start, _stop = self.raw_segment_ranges[_index]
                                                    prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                                    if prevIndex + 1 < nextIndex:
                                                        hit = True
                                                    else:
                                                        hit = False
                                                    break                                        

                                else:
                                    for j in range(1, 3):
                                        if row >= j and _row >= j:
                                            header = self.projected_row_header(row - j, col)                                
                                            _header = self.projected_row_header(_row - j, _col)

                                            if isinstance(header, int) and isinstance(_header, int):
                                                delta_header = header - _header
                                                delta_offset = self.seq_length_from_cell(_row - j, col)
                                                if not delta_offset:
                                                    ...
                                                elif delta_header == delta_offset:
                                                    hit = True
                                                elif abs(delta_header - delta_offset) == 1:
                                                    hit = True
                                                elif delta_header == -delta_offset:
                                                    hit = True

                                                if hit:
                                                    break
                                    else:
                                        _row = row - 1
                                        if len(self.text[_row]) > 3 and self.header_rows and self.is_blank_cell(row, col - 1):
                                            for i in range(index - 1, -1, -1):
                                                row_inspected, col_inspected = self.physical_index_inputs[self.raw_segment_ranges[i][0]][:2]
                                                if row_inspected < _row:
                                                    hit = False
                                                    break

                                                if row_inspected > _row:
                                                    continue

                                                if col_inspected != _col:
                                                    continue

                                                _index = i
                                                _start, _stop = self.raw_segment_ranges[_index]
                                                prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))
                                                if prevIndex + 1 < nextIndex:
                                                    hit = True
                                                else:
                                                    hit = False
                                                break                                        

                            if hit:
                                prevIndex, nextIndex = self.adjust_both_ends(sequences, prevIndex, nextIndex, row, col, _row, _col)

            if not hit:
                continue

            if prevIndex is None:
                prevIndex = std.binary_search(sequences, (_start, _stop), lambda seq, range: seq.compareToRange(range))

            if sequences[prevIndex].next:
                print("WARNING, illegal next poiniter:", sequences[prevIndex], "=>", sequences[prevIndex].next)
                continue

            if sequences[nextIndex].prev:
                print("WARNING, illegal prev poiniter:", sequences[prevIndex].prev, "=>", sequences[nextIndex])
                continue

            sequences[prevIndex].set_next(sequences[nextIndex], score)

        for i, seq in enumerate(sequences):
            if seq.is_used:
                continue

            if seq.next is None:
                codon.append(seq)
                seq.is_used = True
            else:
                seqs = []
                while seq is not None:
                    if seq.is_used:
                        print(f"seq is already used: {seq}")
                        break

                    seqs.append(seq)
                    seq.is_used = True
                    seq = seq.next

                long_discontinuous_confidence = seqs[0].long_discontinuous_confidence
                if long_discontinuous_confidence is not None:
                    del seqs[0].long_discontinuous_confidence
                codon.append(DiscontinuousSequence(*seqs, long_discontinuous_confidence=long_discontinuous_confidence))


    def pq_validity_check(self, pq, id2seq):
        for _, idx_start in pq.queue:
            if len(id2seq[idx_start]) < 2:
                return False
        return True

    def decode_seq_id_relation(self, codon):
        id2seq = {}
        for seq in codon:
            voting = []
            for index, score in seq.decode_relation_ptr().items():
                if index >= 0 and seq.is_illegal_seq_id(index):
                    continue

                voting.append((index, score))

            voting.sort(key=lambda pair: pair[1], reverse=True)

            if not voting:
                continue

            id_start, score = voting[0]
            if id_start < 0:
                continue

            seq.voting = voting

            if id_start not in id2seq:
                id2seq[id_start] = []

            #set id2seq pointer according to the best voting only!
            id2seq[id_start].append((seq, score))


        pq = PriorityQueue()

        for id_start, seqs in id2seq.items():
            if len(seqs) > 1:
                seqs.sort(key=lambda pair: pair[1], reverse=True)
                id2seq[id_start] = seqs
                pq.put((seqs[-1][1], id_start))

        while not pq.empty():
            worst_score, id_start = pq.get()
            seqs = id2seq[id_start]
#             assert len(seqs) > 1
            if len(seqs) < 2:
                continue
            *seqs, (seq_last, _worst_score) = seqs
#             assert _worst_score == worst_score

            id2seq[id_start] = seqs
            if len(seqs) > 1:
                #update keys because the score of this key is altered after deleting the last element;
                pq.put((seqs[-1][1], id_start))

            for i in range(len(seq_last.voting)):
                if seq_last.voting[i][0] == id_start:
                    break
            else:
                continue

            del seq_last.voting[i]
            if i == 0 and seq_last.voting:
                #alteration of new best voting will lead to the alteration of id2seq pointers;
                id_start, new_score = seq_last.voting[0]
                pair = (seq_last, new_score)
                if id_start < 0:
                    seq_last.voting.clear()
                elif id_start not in id2seq:
                    id2seq[id_start] = [pair]
                else:
                    seqs = id2seq[id_start]
#                     assert seqs
                    index = std.binary_search(seqs, pair, lambda a, b: b[1] - a[1])
                    seqs.insert(index, pair)
                    if len(seqs) == 2 or index == len(seqs) - 1:
                        pq.put((seqs[-1][1], id_start))
                    #update keys if the last key is altered or the size of array becomes 2!

        id_to_seq = {}
        dubiousId = set()
        for seq in codon:
            hit = False
            if seq.voting:
                idx_start, score = seq.voting[0]
                if seq.insert_id(*self.coordinates(idx_start)):
                    [idText] = Sequence(self, seq.id.row, seq.id.col, seq.id.lineStart, seq.id.lineStop, seq.id.offsetStart, seq.id.offsetStop, start=idx_start).textSelected
                    if idText in id_to_seq:
                        if isinstance(id_to_seq[idText], list):
                            if any(Levenshtein.distance(seq.textSelectedJoined, _seq.textSelectedJoined) < 2 for _seq in id_to_seq[idText]):
                                id_to_seq[idText].append(seq)
                            else:
                                if score > max(seq.voting[0][1] for seq in id_to_seq[idText]):
                                    for _seq in id_to_seq[idText]:
                                        _seq.delete_id()
                                    id_to_seq[idText] = seq
                                else:
                                    seq.delete_id()

                                dubiousId.add(idText)
                        else:
                            if Levenshtein.distance(seq.textSelectedJoined, id_to_seq[idText].textSelectedJoined) < 2:
                                id_to_seq[idText] = [id_to_seq[idText], seq]
                            else:
                                if score > id_to_seq[idText].voting[0][1]:
                                    id_to_seq[idText].delete_id()
                                    id_to_seq[idText] = seq
                                else:
                                    seq.delete_id()

                                dubiousId.add(idText)

                    else:
                        id_to_seq[idText] = seq

                    hit = True

            if not hit:
                idx_start = -1

            seq._eval_confidence_id(self.digit_indices.index(idx_start))

        self.adjust_by_seq_id(codon)    
        return dubiousId

    #precondition: codon[i + 1].is_single_line() and codon[i + 1].is_cell_single_line()
    #              seq.is_single_line() and seq.is_cell_single_line()
    def search_for_seq_id(self, codon, i):
        seq = codon[i]
        next_id = codon[i + 1].id
        if not i:
            return

        prev_id = codon[i - 1].id
        if not prev_id:
            return

        if next_id.row == codon[i + 1].row and i and prev_id.row == codon[i - 1].row == seq.row - 1:
            next_start = self.indexOf(next_id.row, next_id.col, next_id.lineStart, next_id.offsetStart)
            prev_start = self.indexOf(prev_id.row, prev_id.col, prev_id.lineStart, prev_id.offsetStart)

            index = std.binary_search(self.digit_indices, prev_start)
            assert self.digit_indices[index] == prev_start
            index += 1
            curr_start = self.digit_indices[index]
            if curr_start < next_start:
                seq.insert_id(*self.coordinates(curr_start))
                return True

    def adjust_by_seq_id(self, codon):
        for i in range(len(codon)):
            seq = codon[i]
            seq.adjust_block()

            if seq.id:
                if seq.of_same_block() or seq.is_Sequence:
                    if seq.rowStop == seq.id.row:
                        if seq.type == 1:
                            if len(self.text[seq.id.row][seq.id.col]) == 1 and not seq.tail_textContent:
                                text = self.text[seq.id.row][seq.id.col][0]
                                m = re.match('[acgt]+', text, re.IGNORECASE)
                                if m:
                                    offsetStart = 0
                                    offsetStop = len(m[0])
                                    start = self.indexOf(seq.id.row, seq.id.col, 0, 0)
                                    stop = start + len(m[0])
                                    if all(not tag for tag in self.sequence_tag[start:stop]):
                                        id = seq.id
                                        newSeq = Sequence(self, id.row, id.col, 0, 1, offsetStart, offsetStop, start)
                                        newSeq.id = id

                                        if seq.is_Sequence:
                                            del seq.id
                                            seq = DiscontinuousSequence(seq, newSeq)
                                            codon[i] = seq
                                        else:
                                            del seq.seq[-1].id
                                            seq.seq.append(newSeq)
                                            seq.clear_cache()

                                        seq.seq[-1].id = id
                                        seq.seq[-1]._eval_confidence_id(self.digit_indices.index(self.indexOf(id.row, id.col, id.lineStart, id.offsetStart)))
                                        seq.seq[-1].update_confidence()

                    if i + 1 < len(codon) and 0 < codon[i + 1].row - seq.row <= 2 and seq.startswith("5'-") and codon[i + 1].endswith("-3'") and not codon[i + 1].id:
                        id = seq.id
                        del seq.id
                        codon[i + 1] = codon[i + 1].unshift(seq)
                        codon[i + 1].update_confidence()
                        codon[i + 1].seq[-1].id = id
                        del codon[i]
                        return self.adjust_by_seq_id(codon)

                    for j in range(1, 3):
                        if i >= j and not codon[i - j].id and seq.type == codon[i - j].type:
                            if codon[i - j].of_same_block():
                                if seq.is_single_line() and seq.offsetStart == 0 and seq.is_cell_single_line():
                                    if seq.col == codon[i - j].col and codon[i - j].rowStop == seq.row:
                                        if not self.is_blank_cell(seq.row, seq.col - 1):
                                            continue

                                        codon[i - j] = codon[i - j].push(seq)
                                        codon[i - j].update_confidence()
                                        del codon[i]
                                        return self.adjust_by_seq_id(codon)

            else: #debug: str(seq).startswith('WISAX1NGNTNYAQKX2QX')
                if i + 1 < len(codon) and seq.type == codon[i + 1].type:
                    if codon[i + 1].id:
                        if codon[i + 1].of_same_block():
                            if seq.is_single_line() and seq.offsetStart == 0 and seq.is_cell_single_line() or seq.of_same_block():
                                if seq.col == codon[i + 1].col and seq.rowStop == codon[i + 1].row:
                                    if self.has_seq_id_header_in_row(seq.row) and self.has_seq_id_header_in_row(codon[i + 1].row):
                                        ...
                                    else:
                                        codon[i + 1] = codon[i + 1].unshift(seq)
                                        codon[i + 1].update_confidence()
                                        del codon[i]
                                        return self.adjust_by_seq_id(codon)
                        elif codon[i + 1].is_single_line() and codon[i + 1].is_cell_single_line():
                            if seq.is_single_line() and seq.is_cell_single_line():
                                if seq.col == codon[i + 1].col:
                                    if seq.rowStop == codon[i + 1].row:
                                        hit = False 
                                        if not self.search_for_seq_id(codon, i):
                                            if seq.seq_length < codon[i + 1].seq_length:
                                                ...
                                            elif self.has_seq_id_header_in_row(seq.row) and self.has_seq_id_header_in_row(codon[i + 1].row):
                                                ...
                                            else:
                                                hit = True
                                                codon[i + 1] = codon[i + 1].unshift(seq)
                                                codon[i + 1].update_confidence()
                                                del codon[i]
                                        else:
                                            hit = True

                                        if hit:
                                            return self.adjust_by_seq_id(codon)

                                    elif seq.row == codon[i + 1].row:
                                        codon[i + 1] = codon[i + 1].unshift(seq)
                                        codon[i + 1].update_confidence()
                                        del codon[i]
                                        return self.adjust_by_seq_id(codon)
                    elif seq.col == codon[i + 1].col:
                        if seq.row == codon[i + 1].row or \
                        codon[i + 1].of_same_block(offset=2) and seq.row == codon[i + 1].row - 2:
                            if not self.unicode[seq.stop:codon[i + 1].start].strip():
                                codon[i + 1] = codon[i + 1].unshift(seq)
                                codon[i + 1].update_confidence()
                                del codon[i]
                                return self.adjust_by_seq_id(codon)
                        elif seq.row == codon[i + 1].row - 1 and seq.startswith("5'-") and codon[i + 1].endswith("-3'"):
                            codon[i + 1] = codon[i + 1].unshift(seq)
                            codon[i + 1].update_confidence()
                            del codon[i]
                            return self.adjust_by_seq_id(codon)

                for j in range(2, 4):
                    if i + j < len(codon) and codon[i + j].id and seq.type == codon[i + j].type:
                        if seq.is_single_line() and seq.is_cell_single_line() and seq.col == codon[i + j].col and seq.rowStop == codon[i + j].row:
                            if codon[i + j].is_single_line() and codon[i + j].is_cell_single_line():
                                if not seq.offsetStart and not codon[i + j].offsetStart:
                                    if self.has_seq_id_in_row(seq.row) and self.has_seq_id_in_row(codon[i + j].row):
                                        ...
                                    else:
                                        codon[i + j] = codon[i + j].unshift(seq)
                                        codon[i + j].update_confidence()
                                        del codon[i]
                                        return self.adjust_by_seq_id(codon)
                            elif codon[i + j].of_same_block():
                                if seq.seq_length == codon[i + j].seq[0].seq_length:
                                    if self.has_seq_id_in_row(seq.row) and self.has_seq_id_in_row(codon[i + j].row):
                                        ...
                                    else:
                                        codon[i + j] = codon[i + j].unshift(seq)
                                        codon[i + j].update_confidence()
                                        del codon[i]
                                        return self.adjust_by_seq_id(codon)

                for j in range(1, 3):           
                    if i >= j and codon[i - j].id and seq.type == codon[i - j].type:
                        if codon[i - j].of_same_block():
                            if seq.is_single_line() and seq.offsetStart == 0 and seq.is_cell_single_line() or seq.of_same_block():
                                if seq.col == codon[i - j].col and codon[i - j].rowStop == seq.row:
                                    if seq.is_Sequence:
                                        if not self.is_blank_cell(seq.row, seq.col - 1):
                                            continue

                                        seq.id = codon[i - j].id
                                    else:
                                        if not all(self.is_blank_cell(s.row, s.col - 1) for s in seq.seq):
                                            continue

                                        seq.seq[-1].id = codon[i - j].id

                                    del codon[i - j].seq[-1].id

                                    codon[i - j] = codon[i - j].push(seq)
                                    codon[i - j].update_confidence()
                                    del codon[i]
                                    return self.adjust_by_seq_id(codon)

                        elif codon[i - j].is_single_line():
                            if seq.is_single_line() and seq.is_cell_single_line():
                                if seq.col == codon[i - j].col and codon[i - j].rowStop == seq.row and not self.has_seq_id_in_row(seq.row) and not self.has_seq_id_header_in_cell(seq.row, seq.col):
                                    if self.has_seq_id_header_in_cell(seq.rowStop, seq.col) and self.has_seq_id_in_cell(seq.rowStop, seq.col):
                                        ...
                                    else:
                                        seq.id = codon[i - j].id
                                        del codon[i - j].id

                                        codon[i - j] = codon[i - j].push(seq)
                                        codon[i - j].update_confidence()
                                        del codon[i]
                                        return self.adjust_by_seq_id(codon)
                            elif seq.of_same_block():
                                if seq.col == codon[i - j].col and codon[i - j].rowStop == seq.row and seq.seq[0].seq_length == codon[i - j].seq_length:
                                    seq.seq[-1].id = codon[i - j].id
                                    del codon[i - j].id

                                    codon[i - j] = codon[i - j].push(seq)
                                    codon[i - j].update_confidence()
                                    del codon[i]
                                    return self.adjust_by_seq_id(codon)        

    def preprocess(self, sequence_tag, type_score, codon_type, prev_score, prev_index, relation_score, relation_index, prev_long_score, prev_long_indices):
        self.__dict__['sequence_tag'] = sequence_tag
        self.type_score = type_score
        self.__dict__['codon_type'] = codon_type

        self.__dict__['prev_score'] = prev_score
        self.__dict__['prev_index'] = prev_index

        self.__dict__['relation_score'] = relation_score
        self.__dict__['relation_index'] = relation_index

        self.__dict__['prev_long_indices'] = prev_long_indices
        self.__dict__['prev_long_score'] = prev_long_score
        raw_segment = self.raw_segment


    def decode(self, threshold=0):
        if threshold >= 0.9:
            #ocr process:
            threshold *= 0.21
            codon = self.decode_continuous_sequence()

            self.decode_discontinuous_sequence(codon)

            dubiousId = self.decode_seq_id_relation(codon)

            delete_codon_by_criteria(codon, lambda seq : seq.seq_length_alpha < (9 if seq.type == 'trigraphAA' else 7))

            for seq in codon:
                if seq.confidence_id < threshold / 2 or seq.idText in dubiousId:
                    seq.delete_id()

            self.adjust_confidence_for_ocr_error(codon)

        else:
            codon = self.decode_continuous_sequence()

            self.decode_discontinuous_sequence(codon)

            self.decode_long_discontinuous_sequence(codon)

            self.decode_seq_id_relation(codon)

            delete_codon_by_criteria(codon, lambda seq : seq.seq_length_alpha < (9 if seq.type == 'trigraphAA' else 7))

            for seq in codon:
                if seq.confidence_id < threshold / 2:
                    seq.delete_id()
#            in development mode, there is no need to filter:
            self.adjust_confidence_for_xml_error(codon)

        for seq in codon:
            seq._eval_confidence()

        delete_codon_by_criteria(codon, lambda seq : seq.unconfident(threshold))

        return [c.toObject() for c in codon]

    nucleotide_start = r"\b5(['’\"]-?|['’\"]?-)"
    nucleotide_stop = "(-?3['’\"]|^-?3%\))"
    sequence_alphabet = '[a-z A-Z-]+'
    use_table_style = True

    def textContent(self, arr):
        if not arr:
            return ''

        if isinstance(arr[0], str):
            return '\n'.join(arr)
        else:
            return '\t'.join(['\n'.join(td) for td in arr])

    def adjust_confidence_for_xml_error(self, codon):
        for i, curr in enumerate(codon):
            if curr.is_Sequence:
                seq = self.unicode[curr.start:curr.stop]
                if re.search('[-\)]A[Cc]$', seq):
                    curr = curr.adjust_stop(offset=-2)
                    codon[i] = curr

#            if True:
#                continue
            #for production purposes:
            if curr.type == 3: #deal with trigraphAA
                curr.reduce_confidence()

            elif curr.type == 2:#deal with singleAA
                if self.is_illegal_sequence(curr.unicode):
                    curr.reduce_confidence()

    def is_illegal_sequence(self, seq):
        if not seq or re.search('[^a-zA-Z]', seq):
            return True

        lowerCnt = 0
        upperCnt = 0
        for ch in seq:
            if ch.isupper():
                upperCnt += 1
            elif ch.islower():
                lowerCnt += 1

        if lowerCnt > 0 and upperCnt > 0:
            return True

    def adjust_confidence_for_ocr_error(self, codon):
        textContent = self.textContent

        for i, curr in enumerate(codon):
            if curr.is_Sequence:

                if self.is_illegal_sequence(curr.unicode):
                    curr.reduce_confidence()
                    continue

                if curr.lineStop - curr.lineStart >= 4:
                    curr.reduce_confidence()
                    continue

                row = curr.row
                col = curr.col
                if i:
                    if codon[i - 1].is_Sequence:
                        if row == codon[i - 1].row + 1:
                            if col == codon[i - 1].col:
                                if col and not textContent(self.text[row][:col]).strip():
                                    #a common cell splitted by lines
                                    curr.reduce_confidence()
                                    codon[i - 1].reduce_confidence()
                                    continue

                                if curr.id and codon[i - 1].id:
                                    row_id = curr.id.row
                                    col_id = curr.id.col

                                    _row_id = codon[i - 1].id.row
                                    _col_id = codon[i - 1].id.col

                                    if _col_id == col_id:
                                        if row_id - _row_id == 2:
                                            pos = self.indexOf(row_id, col_id, 0, 0)
                                            _pos = self.indexOf(_row_id, _col_id, 0, 0)
                                            pos_stop = pos + len(textContent(self.text[row_id][col_id]))
                                            _pos_stop = _pos + len(textContent(self.text[_row_id][_col_id]))

                                            if not any(self.lexicon_input[j] == 4 for j in range(pos, pos_stop)) and not any(self.lexicon_input[j] == 4 for j in range(_pos, _pos_stop)):
                                                pos = self.indexOf(row_id - 1, col_id, 0, 0)
                                                pos_stop = pos + len(textContent(self.text[row_id - 1][col_id]))
                                                if any(self.lexicon_input[j] == 4 for j in range(pos, pos_stop)):
                                                    curr.reduce_confidence()
                                                    codon[i - 1].reduce_confidence()
                                                    continue

                if curr.id:
                    row_id = curr.id.row
                    col_id = curr.id.col

                    if col_id < col:
                        if row_id > row:
                            if col < len(self.text[row_id]):
                                pos = self.indexOf(row_id, col, 0, 0)
                                pos_stop = pos + len(textContent(self.text[row_id][col]))
                                hit = False
                                for j in range(pos, pos_stop):
                                    if self.lexicon_input[j] == 6:
                                        hit = True
                                        break

                                if hit:
                                    if re.search(r'\d+', self.unicode[j + 1:pos_stop]):
                                        curr.reduce_confidence()
                                        continue

                            if i:
                                if not codon[i - 1].id and codon[i - 1].is_single_line() and curr.is_single_line():
                                    if codon[i - 1].row == row and codon[i - 1].col == col_id:
                                        idCell = textContent(self.text[row_id][col_id])
                                        pos_id = self.indexOf(row_id, col_id, 0, 0)
                                        pos_id_stop = pos + len(idCell)

                                        if any(self.lexicon_input[j] == 4 for j in range(pos_id, pos_id_stop)):
                                            curr.reduce_confidence()
                                            codon[i - 1].reduce_confidence()
                                            continue

                                if curr.is_single_line():
                                    hit = False
                                    for j in range(i - 1, -1, -1):
                                        if codon[j].row != row or codon[j].col < col_id:
                                            break

                                        if codon[j].id:
                                            continue

                                        hit = True
                                        codon[j].reduce_confidence()

                                    if hit:
                                        curr.reduce_confidence()
                                        continue


                        elif row_id < row:
                            if curr.type == 3:
                                pos = self.indexOf(row, col - 1, 0, 0)
                                pos_stop = pos + len(textContent(self.text[row][col - 1]))
                                if all(LexiconTrait.is_triple(tag) for tag in self.lexicon_input[pos:pos_stop]):
                                    if col + 1 < len(self.text[row]):
                                        nextCell = self.text[row][col + 1]
                                        pos = self.indexOf(row, col + 1, 0, 0)
                                        pos_stop = pos + len(textContent(nextCell))
                                        if all(LexiconTrait.is_triple(tag) for tag in self.lexicon_input[pos:pos_stop]):
                                            curr.reduce_confidence()
                                            continue
                        else:
                            if row >= 1 and col_id < len(self.text[row - 1]):
                                idCell = textContent(self.text[row_id][col_id])
                                previousCell = textContent(self.text[row - 1][col_id])
                                if previousCell:
                                    pos_id = self.indexOf(row_id, col_id, 0, 0)
                                    pos_id_stop = pos_id + len(idCell)

                                    pos = self.indexOf(row - 1, col_id, 0, 0)
                                    pos_stop = pos + len(previousCell)

                                    if any(self.lexicon_input[j] == 4 for j in range(pos, pos_stop)) and not any(self.lexicon_input[j] == 4 for j in range(pos_id, pos_id_stop)):
                                        rowStop = row + 1
                                        hit = False
                                        for j in range(i + 1, len(codon)):
                                            if codon[j].id:
                                                break

                                            if codon[j].is_Sequence:
                                                if codon[j].col == col and codon[j].row == rowStop:
                                                    if codon[j].is_single_line():
                                                        codon[j].reduce_confidence()
                                                        rowStop += 1
                                                        hit = True
                                            else:

                                                for seq in codon[j].seq:
                                                    if seq.col == col and seq.row == rowStop:
                                                        if seq.is_single_line():
                                                            seq.reduce_confidence()
                                                            rowStop += 1
                                                            hit = True

                                                    if not hit:
                                                        break

                                            if not hit:
                                                break

                                        if i and not codon[i - 1].id:
                                            if codon[i - 1].col == col and codon[i - 1].row == row - 1:
                                                if codon[i - 1].is_single_line():                                                    
                                                    codon[i - 1].reduce_confidence()
                                                    hit = True

                                        if hit:
                                            curr.reduce_confidence()
                                            continue

                                if i:
                                    if col + 1 < len(self.text[row]) and not textContent(self.text[row][col + 1]).strip():
                                        if codon[i - 1].col == col and codon[i - 1].row == row - 1:
                                            if not textContent(self.text[row - 1][col - 1]).strip():
                                                if col + 1 < len(self.text[row - 1]) and not textContent(self.text[row - 1][col + 1]).strip():
                                                    curr.reduce_confidence()
                                                    codon[i - 1].reduce_confidence()
                                                    continue

                            if textContent(self.text[row][col - 1]) == 'VH':
                                if row + 1 < len(self.text) and re.match("CDR", textContent(self.text[row + 1][col - 1])):
                                    if col < len(self.text[row + 1]) and re.match(self.sequence_alphabet, textContent(self.text[row + 1][col])):
                                        curr.reduce_confidence()
                                        continue

                            if row + 2 < len(self.text):
                                if col < len(self.text[row + 1]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 1][col])) and not textContent(self.text[row + 1][:col]).strip():
                                    if col < len(self.text[row + 2]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 2][col])) and not textContent(self.text[row + 2][:col]).strip():
                                        curr.reduce_confidence()
                                        continue

                    elif col_id > col:
                        if row_id < row:
                            if i + 1 < len(codon):
                                if codon[i + 1].is_Sequence:
                                    if codon[i + 1].row == row and codon[i + 1].col == col_id:
                                        curr.delete_id()
                                        continue

                            if curr.is_single_line():    
                                if row + 1 < len(self.text) and col < len(self.text[row + 1]):
                                    if re.match(self.sequence_alphabet + '\s*\(SEQ *ID *NO: *\d+\)', textContent(self.text[row + 1][col])):
                                        curr.reduce_confidence()
                                        continue

                        elif row_id > row:
                            if row_id == row + 1:
                                if re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 1][col])):
                                    if re.match('NO\. *\d+', textContent(self.text[row_id][col_id])):
                                        pos = self.indexOf(row, col_id, 0, 0)
                                        pos_stop = pos + len(textContent(self.text[row][col_id]))
                                        if any(self.lexicon_input[j] == 4 for j in range(pos, pos_stop)):
                                            curr.reduce_confidence()
                                            continue
                        else:                            
                            if row + 2 < len(self.text) and col < len(self.text[row + 1]) and col < len(self.text[row + 2]):

                                def reduce_codon_below(i, row, col):
                                    for j in range(i + 1, len(codon)):
                                        if codon[j].is_Sequence:
                                            if codon[j].row > row + 2:
                                                break
                                            if codon[j].col != col:
                                                continue

                                        else:
                                            if codon[j].row > row + 2:
                                                break
                                            if codon[j].col != col:
                                                continue

                                        codon[j].reduce_confidence()

                                if re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 1][col])) and \
                                    re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 2][col])):
                                    if not textContent(self.text[row + 1][col + 1:]).strip() and \
                                        not textContent(self.text[row + 2][col + 1:]).strip():
                                        curr.reduce_confidence()
                                        reduce_codon_below(i, row, col)
                                        continue

                                if re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 1][col])) and \
                                    re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 2][col])):
                                    if not textContent(self.text[row + 1][:col]).strip() and \
                                        not textContent(self.text[row + 2][:col]).strip():
                                        curr.reduce_confidence()
                                        reduce_codon_below(i, row, col)
                                        continue

                            if row + 1 < len(self.text) and col < len(self.text[row + 1]):
                                nextRow = textContent(self.text[row + 1][col])
                                if re.fullmatch(self.sequence_alphabet, nextRow):
                                    if col + 1 < len(self.text[row + 1]):
                                        emptyLines = 0
                                        for j in range(col + 1, len(self.text[row + 1])):
                                            if textContent(self.text[row + 1][j]).strip():
                                                break
                                            emptyLines += 1
                                        else:
                                            curr.reduce_confidence()

                                            for j in range(i + 1, len(codon)):
                                                if codon[j].row > row + 1:
                                                    break

                                                if codon[j].col != col:
                                                    continue

                                                codon[j].reduce_confidence()

                                            continue

                                        if emptyLines >= 2:
                                            curr.reduce_confidence()

                                            for j in range(i + 1, len(codon)):
                                                if codon[j].row > row + 1:
                                                    break

                                                if codon[j].col != col:
                                                    continue

                                                codon[j].reduce_confidence()

                                            continue


                                    if col and not textContent(self.text[row + 1][:col]).strip():
                                        curr.reduce_confidence()
                                        continue

                                    if curr.type == 1:
                                        if curr.unicode.isupper() and re.fullmatch('[ACGTU]+', nextRow):
                                            pos = self.indexOf(row + 1, col, 0, 0)
                                            pos_stop = pos + len(nextRow)
                                            if all(self.sequence_tag[j] == 0 for j in range(pos, pos_stop)):
                                                curr.reduce_confidence()
                                                continue


                            hit = False
                            for j in range(col + 1, col_id + 1):
                                cellText = textContent(self.text[row][j])
                                if cellText.strip():
                                    pos = self.indexOf(row, j, 0, 0)
                                    pos_stop = pos + len(cellText)
                                    if any(self.sequence_tag[k] for k in range(pos, pos_stop)):
                                        hit = True
                                        break
                            if hit:
                                curr.reduce_confidence()
                                continue

                            if i and codon[i - 1].row == row - 1:
                                if not codon[i - 1].id or codon[i - 1].id.row != codon[i - 1].row and codon[i - 1].id.col != codon[i - 1].col:
                                    pos = self.indexOf(row - 1, codon[i - 1].col, 0, 0)
                                    pos_stop = pos + len(textContent(self.text[row - 1][codon[i - 1].col]))

                                    hit = False
                                    if any(self.lexicon_input[j] == 4 for j in range(codon[i - 1].stop, pos_stop)):
                                        hit = True

#                                     row_id == row
                                    if not hit and col_id < len(self.text[row_id - 1]):
                                        pos = self.indexOf(row_id - 1, col_id, 0, 0)
                                        pos_stop = pos + len(textContent(self.text[row_id - 1][col_id]))
                                        if any(self.lexicon_input[j] == 4 for j in range(pos, pos_stop)):
                                            hit = True

                                    if hit:
                                        pos = self.indexOf(row_id, col_id, 0, 0)
                                        pos_stop = pos + len(textContent(self.text[row_id][col_id]))
                                        if not any(self.lexicon_input[j] == 6 for j in range(pos, pos_stop)):
                                            curr.reduce_confidence()
                                            codon[i - 1].reduce_confidence()
                                            continue

                            pos = self.indexOf(row, col, 0, 0)
                            pos_stop = pos + len(textContent(self.text[row][col]))
                            hit = False
                            for j in range(curr.stop, pos_stop):
                                if self.lexicon_input[j] == 6:
                                    hit = True
                                    break

                            if hit:
                                if re.search(r'\d+', self.unicode[j + 1: pos_stop]):
                                    curr.reduce_confidence()                                    
                                    continue

                            if re.match(self.sequence_alphabet, textContent(self.text[row_id][col_id])):
                                curr.reduce_confidence()                                    
                                continue

                    else:

                        def delete_rows_above(i, row, col):
                            curr = codon[i]
                            hit = False

                            rowStop = row
                            for j in range(i - 1, -1, -1):
                                if codon[j].col != col:
                                    continue

                                rowStop -= 1
                                if codon[j].row == rowStop:
                                    if codon[j].id:
                                        break

                                    if re.match(self.sequence_alphabet, textContent(self.text[rowStop][col])):
                                        codon[j].reduce_confidence()
                                        hit = True
                                    else:
                                        break
                                else:
                                    break

                            if hit:
                                curr.reduce_confidence()

                            return hit

                        def delete_rows_below(i, row_id, col_id):
                            curr = codon[i]
                            hit = False
                            pos = self.indexOf(row_id, col_id, 0, 0)
                            pos_stop = pos + len(textContent(self.text[row_id][col_id]))

                            for j in range(pos, pos_stop):
                                if self.lexicon_input[j] == 4:
                                    break
                            else:
                                return

                            if re.match(self.sequence_alphabet, self.unicode[pos:j]):
                                curr.reduce_confidence()
                                return True

                        if row_id == row:
                            if any(re.fullmatch(self.sequence_alphabet, self.text[row][col][line]) for line in range(curr.lineStop, curr.id.lineStart)):
                                curr.reduce_confidence()
                                continue

                            if curr.type == 1:#nucleotide
                                cellText = textContent(self.text[row][col])
                                pos = self.indexOf(row, col, 0, 0)
                                pos_stop = pos + len(cellText)

                                if not re.search(self.nucleotide_stop, self.unicode[curr.stop:pos_stop]):
                                    if row + 1 < len(self.text) and col < len(self.text[row + 1]):
                                        if re.match(self.sequence_alphabet + self.nucleotide_stop, textContent(self.text[row + 1][col])):
                                            curr.reduce_confidence()
                                            continue

                                if not re.search(self.nucleotide_start, self.unicode[pos:curr.start]):
                                    if row >= 1 and col < len(self.text[row - 1]):
                                        if re.search(self.nucleotide_start + self.sequence_alphabet + "$", textContent(self.text[row - 1][col])):
                                            curr.reduce_confidence()
                                            continue

                            if delete_rows_above(i, row, col):
                                continue

                        elif row_id == row + 1:

                            if curr.type == 1:#nucleotide
                                cellText = textContent(self.text[row_id][col])
                                if re.match("[atcg ATCG]+" + self.nucleotide_stop, cellText):
                                    curr.reduce_confidence()
                                    continue

                            if delete_rows_above(i, row, col):
                                continue

                            if delete_rows_below(i, row_id, col_id):
                                continue

                        elif row_id == row + 2:
                            if row + 1 < len(self.text):
                                if col < len(self.text[row + 1]):
                                    if re.fullmatch('[a-zA-Z\n]+', textContent(self.text[row + 1][col])):
                                        curr.reduce_confidence()
                                        continue

                else:
                    lineCnt = curr.lineStop - curr.lineStart
                    if lineCnt == 1:
                        if col:
                            if not textContent(self.text[row][:col]).strip():
                                #a common cell splitted by lines
                                hit = True
                                for index in range(-1, -6, -1):
                                    if row + index >= 0 and row + index < len(self.text) and col < len(self.text[row + index]) and not textContent(self.text[row + index][:col]).strip() and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + index][col])):
                                        continue

                                    hit = False
                                    break

                                if hit:
                                    curr.reduce_confidence()
                                    continue

                                hit = 0
                                for index in range(1, 6):
                                    if row + index < len(self.text) and col < len(self.text[row + index]) and not textContent(self.text[row + index][:col]).strip():
                                        cellText = textContent(self.text[row + index][col])

                                        if re.fullmatch(self.sequence_alphabet, cellText):
                                            hit += 1
                                            continue

                                        if not cellText:
                                            if hit:
                                                hit += 2
                                            else:
                                                hit += 1

                                            break
                                    break

                                if hit >= 2:
                                    curr.reduce_confidence()
                                    continue

                            pos = self.indexOf(row, col - 1, 0, 0)
                            if re.search('-+(\n\w+)?\t-+$', self.unicode[pos:curr.start]):
                                curr.reduce_confidence()
                                continue

                            if row + 1 < len(self.text) and col + 1 < len(self.text[row + 1]) and col + 1 < len(self.text[row]): 
                                if curr.lineStop == len(self.text[row][col]):
                                    if re.fullmatch(r'\d+', textContent(self.text[row][col + 1])) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 1][col])):
                                        if not textContent(self.text[row + 1][col - 1]).strip() and not textContent(self.text[row + 1][col + 1]).strip():
                                            curr.reduce_confidence()
                                            continue

                                    if not textContent(self.text[row + 1][col - 1]).strip():
                                        if not textContent(self.text[row + 1][col + 1]).strip():
                                            if curr.type == 1:
                                                if re.fullmatch('[acgtu ACGTU]+', textContent(self.text[row + 1][col])):
                                                    curr.reduce_confidence()
                                                    continue

                                        if row + 2 < len(self.text) and col < len(self.text[row + 1]) and not textContent(self.text[row + 2][col - 1]).strip():
                                            if curr.type == 2:
                                                first = textContent(self.text[row + 1][col])
                                                second = textContent(self.text[row + 2][col])
                                                if re.fullmatch('[a-z A-Z\n-]+', first) and re.fullmatch('[a-z A-Z\n-]+', second):
                                                    for j in range(i + 1, len(codon)):
                                                        if codon[j].row > row + 2:
                                                            break

                                                        if codon[j].col == col:
                                                            codon[j].reduce_confidence()

                                                    curr.reduce_confidence()
                                                    continue

                            hit = 0
                            for index in range(1, 6):
                                if row + index < len(self.text) and col < len(self.text[row + index]) and not textContent(self.text[row + index][col - 1]).strip():
                                    cellText = textContent(self.text[row + index][col])
                                    if re.fullmatch(self.sequence_alphabet, cellText):
                                        hit += 1
                                        continue

                                    if not cellText:
                                        if hit:
                                            hit += 2
                                        else:
                                            hit += 1
                                        break
                                break

                            if hit >= 3:
                                curr.reduce_confidence()
                                continue


                        if row + 4 < len(self.text):
                            if col + 1 < len(self.text[row]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row][col + 1])):
                                if col + 1 < len(self.text[row + 1]) and not textContent(self.text[row + 1][col]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 1][col + 1])) and \
                                col + 1 < len(self.text[row + 2]) and not textContent(self.text[row + 2][col]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 2][col + 1])) and \
                                col + 1 < len(self.text[row + 3]) and not textContent(self.text[row + 3][col]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 3][col + 1])) and \
                                col + 1 < len(self.text[row + 4]) and not textContent(self.text[row + 4][col]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 4][col + 1])):
                                    curr.reduce_confidence()
                                    continue

                        if row + 1 < len(self.text) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row][col])):
                            #US20120039864A1_81_2

                            if col < len(self.text[row + 1]):
                                nextCell = textContent(self.text[row + 1][col])
                                if nextCell:
                                    pos = self.indexOf(row + 1, col, 0, 0)
                                    pos_stop = pos + len(nextCell)

                                    hit = False
                                    for j in range(pos, pos_stop):
                                        if self.lexicon_input[j] == 4:
                                            hit = True
                                            break

                                    if hit:
                                        if re.match(self.sequence_alphabet, self.unicode[pos:j]):
                                            curr.reduce_confidence()
                                            continue

                        if i + 1 < len(codon):
                            if codon[i + 1].is_single_line() and row == codon[i + 1].row and not codon[i + 1].id:
                                if row >= 1:
                                    _col = codon[i + 1].col
                                    if _col < len(self.text[row - 1]):
                                        cellText = textContent(self.text[row - 1][col])
                                        _cellText = textContent(self.text[row - 1][_col])
                                        if cellText.isdigit() and _cellText.isdigit():
                                            if int(cellText) < int(_cellText):
                                                curr.reduce_confidence()
                                                codon[i + 1].reduce_confidence()
                                                continue

                            if col and not codon[i + 1].is_Sequence:
                                if all(seq.is_single_line() for seq in codon[i + 1].seq):
                                    if all(seq.col == col for seq in codon[i + 1].seq):
                                        rowStop = row
                                        hit = False
                                        for seq in codon[i + 1].seq:
                                            rowStop += 1
                                            if seq.row != rowStop:
                                                break
                                        else:
                                            for k in range(row, row + len(codon[i + 1].seq) + 1):
                                                if textContent(self.text[k][:col]).strip():
                                                    break
                                            else:
                                                curr.reduce_confidence()
                                                codon[i + 1].reduce_confidence()
                                                continue

                        if col + 1 < len(self.text[row]):
                            pos_stop = self.indexOf(row, col + 1, 0, 0) + len(textContent(self.text[row][col + 1]))
                            if i + 1 < len(codon) and re.match('\W*-+(\n\w+)?\t-+|-+\t|\t-+', self.unicode[curr.stop:pos_stop]):
                                if codon[i + 1].row == row and codon[i + 1].col == col + 1 and codon[i + 1].is_single_line() and not codon[i + 1].id: 
                                    curr.reduce_confidence()
                                    codon[i + 1].reduce_confidence()
                                    continue

                        if curr.type == 1:#'nucleotide':
                            currCell = textContent(self.text[row][col])
                            if re.search(' NC$', currCell):
                                if re.match('\s*\d+', textContent(self.text[row][col + 1:])):
                                    curr.reduce_confidence()
                                    continue

                    elif lineCnt >= 2:
                        if col:
                            digitLineCnt = 0
                            for line in self.text[row][col - 1]:
                                if line.isdigit():
                                    digitLineCnt += 1

                            if digitLineCnt >= curr.lineStop - curr.lineStart:
                                curr.reduce_confidence()
                                continue

                if curr.type == 1:#'nucleotide':
                    currCell = textContent(self.text[row][col])
                    if re.search(self.nucleotide_start, currCell):
                        if re.search(self.nucleotide_stop, currCell):
                            ...
                        else:
                            if row + 2 < len(self.text):
                                if col < len(self.text[row + 1]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row + 1][col])):
                                    if col < len(self.text[row + 2]) and re.search(self.nucleotide_stop, textContent(self.text[row + 2][col])):
                                        curr.reduce_confidence()
                                        continue
                    else:
                        if re.search(self.nucleotide_stop, currCell):
                            if row >= 2:
                                if col < len(self.text[row - 1]) and re.fullmatch(self.sequence_alphabet, textContent(self.text[row - 1][col])):
                                    if col < len(self.text[row - 2]) and re.search(self.nucleotide_start, textContent(self.text[row - 2][col])):
                                        curr.reduce_confidence()
                                        continue

                    if row + 1 < len(self.text):
                        if col < len(self.text[row + 1]):
                            if re.match("[a-z A-Z]+" + self.nucleotide_stop, textContent(self.text[row + 1][col])):
                                curr.reduce_confidence()
                                continue

                    if row + 2 < len(self.text):
                        if col < len(self.text[row + 2]):
                            if re.match("[a-z A-Z]+" + self.nucleotide_stop, textContent(self.text[row + 2][col])):
                                curr.reduce_confidence()
                                continue

                    pos = self.indexOf(row, col, 0, 0)
                    pos_stop = pos + len(currCell)

                    if any(self.unicode[j].lower() in 'acgtu' for j in range(curr.stop, pos_stop)):
                        curr.reduce_confidence()
                        continue

                    if any(ch.upper() in Sequence.illegal_nucleotide_alphebet for ch in curr.unicode):
                        curr.reduce_confidence()
                        continue
            else:
                curr.reduce_confidence()

    @computed
    def vocab_inputs(self):
        return [*zip(self.unicode_input, self.ctype_input, self.lexicon_input, self.style_input, self.thead_input)]

    def extract(self, codon, normalize=True):
        last = codon
        dic = Object(orig_seq=[], type=codon.type)
        while True:
            dic.orig_seq.append(self.fetch(last.seq))
            if 'id' in last:
                dic.id = self.fetch(last.id)
                break

            if 'next' not in last:
                break

            last = last.next

        if normalize:
            from bio_seq_full_text_en.normalize import instance
            dic.orig_seq = '\t'.join(['\n'.join(s) for s in dic.orig_seq])
            dic.orig_seq = re.sub('_', '', dic.orig_seq)
            type = dic['type']
            dic['type'] = type.upper()
            if dic['type'] != 'NUCLEOTIDE':
                dic['type'] = 'PROTEIN'

            instance.seq_normalize_select(dic)
            dic['type'] = type
        else:
            dic.seq = '\t'.join(['\n'.join(s) for s in dic.orig_seq])
            del dic.orig_seq
            if dic.id:
                dic.id, = dic.id

        return dic.serialize()

    def fetch(self, dic):
        [*lines] = self.text[dic.row][dic.col][dic.lineStart:dic.lineStop]
        lines[-1] = lines[-1][:dic.offsetStop]
        lines[0] = lines[0][dic.offsetStart:]
        return lines

    def style_type(self, row, col, line, ptr):
        offsetStart = ptr['offsetStart']
        offsetStop = ptr['offsetStop']        
        this_set = Range(offsetStart, offsetStop)

        style = std.getitem(self.style, row, col, line)

        style_intersected = {}
        for tag in style:
            set = style[tag]
            set = Union(**set) if 'args' in set else Range(**set)

            intersection = set & this_set

            if intersection.is_EmptySet:
                continue

            style_intersected[tag] = intersection

        if not style_intersected:
            return

        indicator = [dict(className=ptr['className']) for i in range(offsetStop - offsetStart)]

        def processRangeObject(set):
            start = set.start
            stop = set.stop
            for i in range(start, stop):
                className = indicator[i]['className']
                if className:
                    indicator[i]['className'] += ' ' + tag
                else:
                    indicator[i]['className'] = tag

        for tag in style_intersected:
            set = style_intersected[tag]
            set = set.__add__(-offsetStart)
            if set.is_Range:
                processRangeObject(set)
            else:
                for set in set.args:
                    processRangeObject(set)

        interval = []
        i = 0
        while i < len(indicator):
            j = i + 1
            while j < len(indicator):
                if indicator[j]['className'] != indicator[i]['className']:
                    break
                j += 1

            className = indicator[i]['className']
            if not className:
                className = ptr['className']

            interval.append(dict(offsetStart=i + offsetStart, offsetStop=j + offsetStart, className=className))
            i = j

        return interval


    def detect_style(self, row, col, line, interval):
        style = std.getitem(self.style, row, col, line)
        if style:
            i = 0
            while i < len(interval):
                ptr = interval[i]

                style_type = self.style_type(row, col, line, ptr)
                if isinstance(style_type, list):
                    interval = interval[:i] + style_type + interval[i + 1:]
                    i += len(style_type) - 1
                elif style_type:
                    ptr['className'] += f" {style_type}"

                i += 1

        return interval


    @property
    def htmlContent(self):
        if self.use_table_style:
            html = '<html><body><table border="1" style="white-space:pre; font-family:Consolas;">\n'
        else:
            html = '<table border="1">\n'
        table = []
        for row in range(len(self.text)):

            tr = []
            for col in range(len(self.text[row])):
                td = []

                style = std.getitem(self.style, row, col)

                for line in range(len(self.text[row][col])):
                    lineText = self.text[row][col][line]
                    if style and line < len(style):
                        interval = [dict(offsetStart=0, offsetStop=len(lineText), className='')]
                        interval = self.detect_style(row, col, line, interval)
                        textContents = []
                        for obj in interval:
                            offsetStart = obj['offsetStart']
                            offsetStop = obj['offsetStop']
                            className = obj['className']
                            textContent = lineText[offsetStart:offsetStop]

                            for tag in className.split(' '):
                                if tag in ('b', 'bold'):
                                    textContent = f"<b>{textContent}</b>"
                                    continue

                                if tag in ('i', 'italic'):
                                    textContent = f"<i>{textContent}</i>"
                                    continue

                                if tag in ('u', 'uline'):
                                    textContent = f"<u>{textContent}</u>"
                                    continue

                                if tag in ('sub', 'subscript'):
                                    textContent = f"<sub>{textContent}</sub>"
                                    continue

                                if tag in ('sup', 'super', 'superscript'):
                                    textContent = f"<sup>{textContent}</sup>"
                                    continue                                    

                            textContents.append(textContent)

                        td.append(''.join(textContents))
                    else:
                        td.append(self.text[row][col][line])    

                td = '<br>'.join(td)

                css = []

                rowspan = std.getitem(self.rowspan, row, col)
                if rowspan:
                    css.append(f"rowspan={rowspan}")

                colspan = std.getitem(self.colspan, row, col)
                if colspan:
                    css.append(f"colspan={colspan}")

                align = std.getitem(self.align, row, col)
                if align:
                    if align == 'justify':
                        css.append('style="text-align:justify;text-justify:distribute-all-lines;text-align-last:justify;"')
                    else:
                        css.append(f"align={align}")

                valign = std.getitem(self.valign, row, col)
                if valign:
                    css.append(f"valign={valign}")
                elif rowspan:
                    css.append(f"valign=top")

                if css:
                    css = ' '.join(css)
                    td = f"<td {css}>" + td + '</td>'    
                else:
                    td = '<td>' + td + '</td>'

                tr.append(td)

            tr = ''.join(tr)
            tr = '<tr>' + tr + '</tr>'

            table.append(tr)

        html += '\n'.join(table)
        if self.use_table_style:
            html += '\n</table></body></html>'
        else:
            html += '\n</table>'
        return html

    def reach_the_bottom(self, last):
        if last.seq.row == len(self.text) - 1 or last.seq.row == len(self.text) - 2 and not self.textContent(self.text[-1]).strip():
            if last.seq.lineStop == last.seq.lineStart + 1 and last.seq.offsetStop == len(self.text[last.seq.row][last.seq.col][0]):
                return True

    def reach_the_top(self, first):
        if len(self.text[first.seq.row]) == 1:
            if first.seq.row == 0 or not self.textContent(self.text[0]).strip() and first.seq.row == 1:
                return True

    def is_connected_with(self, other):
        if not self.codon or not other.codon:
            return

        last = self.codon[-1]
        first = other.codon[0]

        if last.type != first.type:
            return

        lastSeq = lastSeqBlock(last) if last.next else last

        if not lastSeq.id or lastSeqBlock(first).id:
            return

        if len(self.text[lastSeq.seq.row]) == 1 or len(self.text[last.seq.row]) == 2 and last.seq.col == 0 and re.search(r'SEQ ID NO: *\d+', self.textContent(self.text[last.seq.row][last.seq.col + 1])):
            return self.reach_the_bottom(lastSeq) and other.reach_the_top(first)


    def increment_row(self, rows):
        for codon in self.codon:
            last = codon
            while True:
                last.seq.row += rows
                if last.next:
                    last = last.next
                else:
                    if last.id:
                        last.id.row += rows
                    break

    def join(self, other):
        other.increment_row(len(self.text))
        former = codon_to_array(self.codon[-1], False)
        latter = codon_to_array(other.codon[0], False)

        id = former[-1].id
        if id:
            del former[-1].id
            assert not latter[-1].id
            latter[-1].id = id

        former[-1].next = latter[0]
        self.codon[-1] = former[0]
        self.codon += other.codon[1:]

        if other.rowspan:
            self.rowspan += [None] * (len(self.text) - len(self.rowspan)) + other.rowspan

        if other.colspan:
            self.colspan += [None] * (len(self.text) - len(self.colspan)) + other.colspan

        if other.align:
            self.align += [None] * (len(self.text) - len(self.align)) + other.align

        if other.valign:
            self.valign += [None] * (len(self.text) - len(self.valign)) + other.valign

        if other.style:
            self.style += [None] * (len(self.text) - len(self.style)) + other.style

        self.text += other.text

def codon_to_array(codon, seq=True):
    last = codon
    seqs = []
    while True:
        if seq:
            seqs.append(last.seq)
        else:
            seqs.append(last)
        last = last.next
        if not last:
            break

    return seqs

def html2text(html, dict=True):
    json = []
    for tr in re.finditer('<tr>(.*?)</tr>', html):
        elements = []
        for td in re.finditer('<td((?: \w+="\w+")*)>(.*?)<\/td>', tr[1]):
            style = parse_style(td[1])
            obj = Object()
            for attr in style:
                if attr == 'rowspan':
                    obj.rowspan = int(style[attr])
                elif attr == 'colspan':
                    obj.colspan = int(style[attr])
                elif attr == 'align':
                    obj.align = style[attr]
                elif attr == 'valign':
                    obj.valign = style[attr]

            obj.text = re.split('<br/?>', td[2])
            elements.append(obj)
        json.append(elements)

    return json2data(json) if dict else json


from html import unescape
# https://docs.python.org/3/library/html.entities.html

def parse_line(text):
#     removing <chemistry-cwu></chemistry-cwu>
    from markov.segment.en import construct_rich_text_safe
    text = re.sub(r'<(chemistry-[-\w]+)(?: [-\w]+="[^"]+")*>([\s\S]*?)</\1>', lambda m : m[2], text)
    text = re.sub('<(img|image|(chemistry|custom)-[-\w]+|mi) ([^/>]*?)/>', lambda m : f"<{m[1]} />", text)
    text = re.sub('<!--.*-->', lambda _ : "", text)
    text = unescape(text)
    text = re.sub('\t', "→", text)
    text = re.split('<br *\/?>|\r+\n', text);

    texts = []
    styles = {}
    for line in range(len(text)):
        lineText = text[line]

        json = construct_rich_text_safe(lineText)

        texts.append(json.text)

        style = json.style
        if style:
            for key, value in style.items():
                style[key] = value.dict

            styles[line] = style

    json = Object()
    json.text = texts
    if styles:
        json.style = styles

    return json


def process_entry(match):
    text = match[3]

    if text is None:
        css = match[1]
        text = ''
    else:
        css = match[2]

    obj = Object()

    if css:
        kwargs = parse_style(css)

        if kwargs.namest and kwargs.nameend:
            colStart = re.search(r'\d+', kwargs.namest)
            if not colStart and kwargs.namest == 'offset':
                colStart = ['0']

            colEnd = re.search(r'\d+', kwargs.nameend)

            if colStart and colEnd:
                colStart = int(colStart[0])
                colEnd = int(colEnd[0])

                colspan = colEnd - colStart + 1
                if colspan > 1:
                    obj.colspan = colspan

        if kwargs.morerows:
            obj.rowspan = int(kwargs.morerows) + 1

        if kwargs.align and kwargs.align != 'left':
            obj.align = kwargs.align

        if kwargs.valign and kwargs.valign != 'top':
            obj.valign = kwargs.valign

    jsonLine = parse_line(text)
    obj.text = jsonLine.text

    if jsonLine.style:
        obj.style = jsonLine.style

    return obj

def process_row_text(text):
    text = text[1].strip();
    return [*map(process_entry, re.finditer(r'<entry *([^>]*)\/>|<entry *([^>]*)>([\s\S]*?)</entry>', text))] 

def parse_row(text):
    return [*map(process_row_text, re.finditer(r'<row[^>]*>([\s\S]*?)</row>', text))]


def json2data_append_header(json, pn_prefix, max_char_length=4096):
    arr = json2data(json, True, max_char_length=max_char_length)
    if isinstance(arr, list):
        firstJson = arr[0]
        batchTagger = BatchAhocorasickTagger(**firstJson)
        text, rowspan, colspan, align, valign, style, thead = batchTagger.scan_for_header()
        if text:
            for i in range(1, len(arr)):
                batchTagger = BatchAhocorasickTagger(**arr[i])
                batchTagger.text = text + batchTagger.text
                batchTagger.rowspan = rowspan + batchTagger.rowspan
                batchTagger.colspan = colspan + batchTagger.colspan
                batchTagger.align = align + batchTagger.align
                batchTagger.valign = valign + batchTagger.valign
                batchTagger.style = style + batchTagger.style
                batchTagger.thead = thead + batchTagger.thead
                arr[i] = batchTagger.json

        for i, obj in enumerate(arr):
            obj['pn'] = pn_prefix + '~' + str(i)

    else:
        arr['pn'] = pn_prefix
        arr = [arr]
    return arr

def json2data(json, split=False, max_char_length=4096):
    if split:
        char_length = len(json) - 1 + sum(map(lambda tr : len(tr) - 1 + sum(map(lambda td : len(td.text) - 1 + sum(map(lambda text: len(text), td.text)), tr)), json))
        if char_length > max_char_length:
            length = len(json) // 2
            if not length:
                return []

            print(f'char_length {char_length} is too long, spliting the table into 2 smaller parts...');
            former = json[0:length]
            latter = json[length:]

            former = json2data(former, True)
            latter = json2data(latter, True)

            if isinstance(former, list):
                return former + latter if isinstance(latter, list) else [*former, latter]
            else:
                return [former, *latter] if isinstance(latter, list) else [former, latter]

    text = [None] * len(json)
    rowspan = {}
    colspan = {}
    align = {}
    valign = {}
    style = {}
    thead = {}

    colwidth = []

    for row in range(len(json)):
        for col in range(len(json[row])):
            td = json[row][col]
            if td.colwidth:
                if col >= len(colwidth):
                    colwidth += [None] * (col - len(colwidth) + 1)
                colwidth[col] = min(colwidth[col], td.colwidth) if colwidth[col] else td.colwidth

    for row in range(len(json)):
        for col in range(len(json[row])): 
            if text[row] is None:
                text[row] = [None] * len(json[row])

            td = json[row][col]
            text[row][col] = td.text

            if td.rowspan:
                if row not in rowspan:
                    rowspan[row] = {}

                rowspan[row][col] = td.rowspan

            if td.colspan:
                if row not in colspan:
                    colspan[row] = {}

                colspan[row][col] = td.colspan    

            if td.align:
                if row not in align:
                    align[row] = {}

                align[row][col] = td.align    

            if td.valign:
                if row not in valign:
                    valign[row] = {}

                valign[row][col] = td.valign    

            if td.style:
                if row not in style:
                    style[row] = {}

                style[row][col] = td.style

            if td.thead:
                if row not in thead:
                    thead[row] = {}

                thead[row][col] = td.thead

            if td.colwidth and col < len(colwidth) and colwidth[col] and td.colwidth > colwidth[col]:
                if row not in colspan or col not in colspan[row]:
                    if row not in colspan:
                        colspan[row] = {}

                    colspan[row][col] = 0
                    width_accumulated = 0
                    _col = col
                    while td.colwidth > width_accumulated:
                        colspan[row][col] += 1                                    
                        if _col < len(colwidth) and colwidth[_col]:
                            width_accumulated += colwidth[_col]
                            _col += 1
                        else:
                            break

    return dict(text=text, rowspan=rowspan, colspan=colspan, align=align, valign=valign, style=style, thead=thead)

def parse_style(css):
    kwargs = Object()
    for style in re.finditer(r'(\w+)=\"(\w+)\"', css):
        key = style[1]
        value = style[2]
        kwargs[key] = value

    return kwargs

def get_table_id(thead):
    for head in thead:
        for td in head:
            m = re.search('table\s+(\w+(\s+\w+)*)', ''.join(td.text), re.IGNORECASE)
            if m:
                return m[1]

def process_section(xml, pn_prefix, threshold=None, training=None, torch=True, pointer=None, max_char_length=4096, join=True):
    if torch:
        from parsers.codon import extractor

    data = []
    for table in re.finditer(r'(?:<(p|paragraph) id="([^"]+)" (?:num|lvl)="([^"]+)">(?:[\s\S](?!</(?:\1|table)>))*)?<(tables|table-cwu|sequence-cwu) (id|num)="([^"]+)"[^>]*>([\s\S]+?)</\4>', xml):
        p = table[1]
        p_id = table[2]

        if p_id and (p_id.startswith("p-") or p_id.startswith("P-")):
            p_id = p_id[2:]
            if not p_id.isdigit():
                p_id = ''
        else:
            p_id = None

        if p == 'p':
            num = table[3]
            if not num:
                num = p_id
            elif p_id is not None:
                if not num.isdigit() or num.startswith('000'):
                    num = p_id
        else:
            num = p_id

#         table_type = table[4]
        idTag = table[5]
        table_uuid = table[6]
        if idTag == 'num':
            table_uuid = f"{idTag}:{table_uuid}"

        text = table[7]
        text = re.search(r'<table[^>]*>([\s\S]*?)</table>', text)
        if not text:
            continue

        table_id = None

        text = text[1].strip()

        title = re.search(r'<title[^>]*>([\s\S]*?)</title>', text)
        if title:
            title = parse_line(title[1].strip())
            table_id = get_table_id([[title]])

        json = []

        for tgroup in re.finditer(r'<tgroup[^>]*>([\s\S]*?)</tgroup>', text):
            tgroup = tgroup[1].strip()

            colspec = []

            offsetIsDetected = False
            for css in re.finditer(r'<colspec *([^>]*)\/>', tgroup):
                css = css[1].strip()
                css = parse_style(css)
                colnum = None
                if css.colnum:
                    colnum = int(css.colnum) - 1
                elif css.colname:
                    if css.colname.isdigit():
                        colnum = int(css.colname) if offsetIsDetected else int(css.colname) - 1
                    elif re.match('^c(\d+)$', css.colname):
                        digit = css.colname[1:]
                        colnum = int(digit) if offsetIsDetected else int(digit) - 1
                    else:
                        offsetIsDetected = True
                        if css.colname.lower() != 'offset':
                            print("warning: css.colname.lower() != 'offset'", f"{css.colname.lower()} != 'offset'")
                        colnum = 0

                if colnum is not None:
                    if colnum >= len(colspec):
                        colspec += [None] * (colnum - len(colspec) + 1) 
                    colspec[colnum] = css

                    if css.colwidth:
                        m = re.match('(\d+)(pt|mm)', css.colwidth)
                        css.colwidth = int(m[1]) if m else None

            thead = re.search(r'<thead[^>]*>([\s\S]*?)</thead>', tgroup)
            thead = parse_row(thead[1].strip()) if thead else []

            for head in thead:
                if len(head) > 1:
                    for th in head:
                        th.thead = 'head'

            if table_id is None:
                table_id = get_table_id(thead)

            tbody = re.search(r'<tbody[^>]*>([\s\S]*?)</tbody>', tgroup)
            if not tbody:
                continue

            tbody = parse_row(tbody[1].strip())

            for col in range(len(colspec)):
                align = colspec[col].align
                if align and align != 'left':
                    for head in thead:
                        if col < len(head) and not head[col].align:
                            head[col].align = align

                    for body in tbody:
                        if col < len(body) and not body[col].align:
                            body[col].align = align

                valign = colspec[col].valign
                if valign and valign != 'top':
                    for head in thead:
                        if col < len(head) and not head[col].valign:
                            head[col].valign = valign

                    for body in tbody:
                        if col < len(body) and not body[col].valign:
                            body[col].valign = valign

                colwidth = colspec[col].colwidth
                if colwidth:
                    for head in thead:
                        if col < len(head) and not head[col].colwidth:
                            head[col].colwidth = colwidth

                    for body in tbody:
                        if col < len(body) and not body[col].colwidth:
                            body[col].colwidth = colwidth


            json += thead + tbody

        if not json:
            continue

        if title:
            title.colspan = max(map(lambda tr : len(tr), json))
            title.align = 'center'
            title.thead = 'title'
            title = [title]
            json.insert(0, title)

        unique_table_id = f'{pn_prefix}${num}' if num else pn_prefix
        if table_id:
            unique_table_id = f'{unique_table_id}_{table_id}'

        unique_table_id = f'{unique_table_id}-{table_uuid}'

        jsonArray = json2data_append_header(json, unique_table_id, max_char_length=max_char_length)

        jsonArrayConcatenated = []

        for i, json in enumerate(jsonArray):
            batchTagger = BatchAhocorasickTagger(**json)

            codon = extractor.instance.predict(batchTagger, threshold=threshold) if torch else []

            batchTagger.codon = codon
            if join and jsonArrayConcatenated and jsonArrayConcatenated[-1].is_connected_with(batchTagger):
                jsonArrayConcatenated[-1].join(batchTagger)
            else:
                jsonArrayConcatenated.append(batchTagger)

        for batchTagger in jsonArrayConcatenated:
            if pointer:
                json = batchTagger.json
                json['training'] = ~random.randrange(0, 2) if training is None else training
            else:
                json = {}
                # json['paragraph_number'] = num
                # json['table_id'] = table_id
                codon = [batchTagger.extract(codon) for codon in batchTagger.codon]

                for dic in codon:
                    dic['seq'] = dic['orig_seq']
                    del dic['orig_seq']

                    if 'clean_seq' in dic:
                        del dic['clean_seq']

                    if 'norm_type' in dic:
                        del dic['norm_type']

                    if 'id' in dic:
                        dic['seq_id'] = dic['id'][0]
                        del dic['id']

                    dic['type'] = dic['type'].upper()
                    if dic['type'] != 'NUCLEOTIDE':
                        dic['type'] = 'PROTEIN'

                    dic['paragraph_number'] = num
                    dic['table_id'] = table_id

                json = codon

            data.append(json)

    return data

def xml2text(xml, name=None, threshold=None, training=None, torch=True, pointer=None, max_char_length=4096, join=True):
    if name:
        extIndex = name.rindex(".")
        print('processing xml:', name)
        pn_prefix = name[:extIndex]
    else:
        pn_prefix = 'xml'

    if training is not None:
        training = ~int(training)

    description_sequences = []
    for description in re.finditer(r'<description id="([^"]+)"[^>]*>([\s\S]+?)</description>', xml):
        description_sequences += process_section(description[2], pn_prefix, threshold, training, torch, pointer, max_char_length, join)

    claim_sequences = []
    for claims in re.finditer(r'<claims id="([^"]+)"[^>]*>([\s\S]+?)</claims>', xml):
        claim_sequences += process_section(claims[2], pn_prefix, threshold, training, torch, pointer, max_char_length)

    return dict(description_sequences=description_sequences, claim_sequences=claim_sequences)

def lastSeqBlock(last):
    if last is None:
        return last

    while 'next' in last:
        last = last.next        
    return last


def lineStopOfSeqBlock(codon): 
    if 'next' in codon:
        return lineStopOfSeqBlock(codon.next)
    return codon.seq.lineStop


def merge(codon, dic):
    newSeq = dic.seq
    seq = codon.seq
    if seq.row == newSeq.row and seq.col == newSeq.col:
        if 'id' in codon:
            if codon.id == dic.id:
                del codon.id
                codon.next = dic
                return True                
        elif 'next' in codon:
            merge(codon.next, dic)
            return True


class CodonPredictor:

    def match_digits(self, line):
        return re.search('\d+([, ]\d+)*', line)

    def __init__(self, text, threshold=0):
        self.text = text
        self.threshold = float(threshold)

        self.codon = [] 
        self.seqID = [None] * len(text)
        for row, tr in enumerate(text):
            self.seqID[row] = [None] * len(tr)
            for col, td in enumerate(tr):
                self.seqID[row][col] = [None] * len(td)

        self.hit = None

    def unregisterID(self, dic):
        id = dic.id
        row = id.row
        col = id.col
        lineStart = id.lineStart
        self.seqID[row][col][lineStart] = None
        del dic.id

    def distance_between_seqid(self, dic):
        if dic.seq.row == dic.id.row and dic.seq.col == dic.id.col:
            if dic.seq.lineStart <= dic.id.lineStart:
                if dic.id.lineStart < dic.seq.lineStop:
                    return 0
                return dic.id.lineStart - dic.seq.lineStop + 1
            else:
                return dic.seq.lineStart - dic.id.lineStart 

        return float("inf")

    def registerID(self, dic, force=False):
        id = dic.id
        row = id.row
        col = id.col
        lineStart = id.lineStart

        hit = self.seqID[row][col][lineStart]
        hit = lastSeqBlock(hit)

        if force or not hit or 'id' not in hit:
            self.seqID[row][col][lineStart] = dic
            self.hit = dic
            return True

        if self.distance_between_seqid(dic) < self.distance_between_seqid(hit):
            del hit.id

            self.seqID[row][col][lineStart] = dic
            self.hit = dic                
            return True
        else:
            del dic.id
            return False

    @property
    def lastSeq(self):
        return self.last.seq

    @property
    def last(self):
        return self.codon[-1]

    def process_short_line(self, row, col, k):
        line = self.text[row][col][k]
        if self.tagger.ner_result:
            offsetStop, stop, index = self.tagger.ner_result[0]
        else: 
            offsetStop = len(line)

        while offsetStop and line[offsetStop - 1] == ' ':
            offsetStop -= 1

        if not offsetStop:
            return

        if offsetStop == 1:
            if offsetStop < len(line) and line[offsetStop].isdigit() and offsetStop + 1 < len(line) and not line[offsetStop + 1].isalpha():
                return

        td = self.text[row][col]
        lastSeq = self.lastSeq
        if lastSeq.row == row and lastSeq.col == col:
            if lastSeq.lineStop == k and lastSeq.offsetStop == len(td[k - 1]):
                count = self.parallel_count(row, col, k)
                if count > 1:
                    last = lastSeqBlock(self.codon[-count])
                    dic = Object(seq=Object(
                        row=row,
                        col=col,
                        lineStart=k,
                        lineStop=k + 1,
                        offsetStart=0,
                        offsetStop=offsetStop,
                        confidence=1 / count))
                    if last.id:
                        dic.id = last.pop('id')
                    last.next = dic                    
                else:
                    lastSeq.offsetStop = offsetStop
                    lastSeq.lineStop += 1
                    lastSeq.confidence *= 0.9
                return

            if not td[k - 1] and lastSeq.lineStop == k - 1 and lastSeq.offsetStop == len(td[k - 2]): 
                lastSeq.offsetStop = offsetStop
                lastSeq.lineStop += 2
                lastSeq.confidence *= 0.84

        if lineStopOfSeqBlock(self.last) == k:
            last = lastSeqBlock(self.last)

            lastSeq = last.seq
            if lastSeq.lineStop == k:
                if lastSeq.offsetStop == len(td[k - 1]) and td[k - 1][-1].isupper() == td[k][0].isupper():
                    lastSeq.lineStop += 1
                    lastSeq.offsetStop = offsetStop
                    lastSeq.confidence *= 0.8
                elif lastSeq.offsetStop == len(td[k - 1]) - 1 and td[k - 1][-2].isupper() == td[k][0].isupper():
                    offsetStart = 0
                    dic = Object(seq=Object(
                        row=row,
                        col=col,
                        lineStart=k,
                        lineStop=k + 1,
                        offsetStart=offsetStart,
                        offsetStop=offsetStop,
                        confidence=self.confidence(line, offsetStart, offsetStop)))
                    if last.id:
                        dic.id = last.pop('id')
                    last.next = dic                    

    def is_single_alpha(self, row, col):
        td = self.text[row][col]
        if len(td) == 1:
            [line] = td
            if len(line) == 1:
                return line.isalpha()

    def process_segment_with_phrases_look_ahead(self, row, col, k):
        if not k:
            return

        m = self.previousTagger.match_number_after_header()
        if not m:
            return

        headerStart, headerStop = m.pop('header')        

        seq = self.tagger.dna_detect(usePhraseCount=False)
        if not seq:
            return

        line = self.text[row][col][k]
        offsetStart, offsetStop = self.strip_specials(line, *seq)
        if offsetStop - offsetStart < 7:
            return

        dic = Object(seq=Object(
            row=row,
            col=col,
            lineStart=k,
            lineStop=k + 1,
            offsetStart=offsetStart,
            offsetStop=offsetStop,
            confidence=self.confidence(line, offsetStart, offsetStop)))

        dic.id = Object(row=row, col=col, lineStart=k - 1, lineStop=k) | m
        self.registerID(dic)

        self.codon.append(dic)

    def process_discontinuous_chars(self, row, col, k):
        for _col in range(col, len(self.text[row])):
            if not self.is_single_alpha(row, _col):
                colStop = _col
                break
        else:
            colStop = len(self.text[row])

        if not colStop - col:
            return

        if self.codon:
            last = lastSeqBlock(self.last)
            lastSeq = last.seq
            if lastSeq.row == row and self.is_single_alpha(row, lastSeq.col) and lastSeq.col == col - 1:
                dic = Object(seq=Object(
                    row=row,
                    col=col,
                    lineStart=k,
                    lineStop=k + 1,
                    offsetStart=0,
                    offsetStop=1,
                    confidence=0.95))
                last.next = dic
                return

        if colStop - col < 14:
            return

        dic = Object(seq=Object(
            row=row,
            col=col,
            lineStart=k,
            lineStop=k + 1,
            offsetStart=0,
            offsetStop=1,
            confidence=0.95))

        self.codon.append(dic)

    def lineStart(self, row, col):
        lines = self.seqID[row][col]
        for k, dic in enumerate(lines):
            if dic is None:
                return k

        return len(lines)

    def check_cols(self, row, col, k, dic):
        tr = self.text[row]
        if not self.hit and col >= 1:
            lineStart = self.lineStart(row, col - 1)
            prevTagger = AhocorasickTagger(tr[col - 1][lineStart:])
            m = prevTagger.match_number_after_header()
            if m:
                headerOffset = m.pop('header')
                m.lineStart += lineStart
                m.lineStop += lineStart

                dic.id = Object(row=row, col=col - 1) | m
                self.registerID(dic)

            if not self.hit and prevTagger.header():
                m = self.tagger.match_number()
                if m:
                    dic.id = Object(row=row, col=col, lineStart=k, lineStop=k + 1) | m
                    self.registerID(dic)                    

            if not self.hit and col >= 2:
                _tagger = AhocorasickTagger(tr[col - 2])
                m = _tagger.match_number_after_header()
                if m:
                    headerOffset = m.pop('header')
                    dic.id = Object(row=row, col=col - 2) | m
                    self.registerID(dic)                    

                if not m and not self.hit and _tagger.header():
                    m = AhocorasickTagger(tr[col - 1]).match_number()
                    if m:
                        dic.id = Object(row=row, col=col - 1) | m
                        self.registerID(dic)                        

                if self.hit and self.codon:
                    if merge(self.last, dic):
                        return                    

                if not self.hit and col >= 3:
                    if AhocorasickTagger(tr[col - 3], tr[col - 2]).header():
                        m = AhocorasickTagger(tr[col - 1]).match_number()
                        if m: 
                            dic.id = Object(row=row, col=col - 1) | m
                            self.registerID(dic)                            

        if not self.hit and col + 1 < len(tr):
            # the paralleled line of  the next column is the header for segment-id
            m = AhocorasickTagger(tr[col + 1]).match_number_after_header()
            if m:
                headerOffset = m.pop('header')
                dic.id = Object(row=row, col=col + 1) | m
                self.registerID(dic)

    def parallel_count(self, row, col, k):
        count = 2
        while True:
            if len(self.codon) < count:
                break

            last = lastSeqBlock(self.codon[-count])          
            if last and last.seq.row == row and last.seq.col == col and last.seq.lineStart == k - 1 and last.id:
                ...
            else:
                break
            count += 1

        count -= 1
        return count

    def collect_seqs(self, row, col, k, count):
        seqs = self.tagger.detect_parallel(row, col, k)

        if seqs and len(seqs) > count:
            seqs.sort(key=lambda seq: seq.offsetStop - seq.offsetStart, reverse=True)
            seqs = seqs[:count]
            seqs.sort(key=lambda seq: seq.offsetStart)

        return seqs

    def is_leadingDigits(self):
        if len(self.text) == 1 and len(self.text[0]) == 1:
            for i in range(0, min(4, len(self.text[0][0]))):
                if re.match('([-~] *\d+ +)', self.text[0][0][i] + ' '):
                    return True        

    def is_triple_letter_sequence(self, dic): 
        seq = dic.seq
        if seq.lineStart != seq.lineStop - 1:
            return

        line = self.text[seq.row][seq.col][seq.lineStart][seq.offsetStart:seq.offsetStop]

        lengthCount = defaultdict(int)
        for m in re.finditer(r'\b[a-zA-Z]+\b', line):
            start, end = m.start(), m.end()
            length = end - start
            lengthCount[length] += length if end == len(line) else length + 1

        if not lengthCount:
            return
        return lengthCount.get(3, 0) / sum(lengthCount.values()) >= 0.87

    def is_paralleled_line(self, dic):
        seq = dic.seq
        row = seq.row
        col = seq.col
        ID = self.last.id
        lastSeq = self.lastSeq
        tr = self.text[row]
        return ID.row == row and ID.col == col + 1 and \
        lastSeq.lineStart == ID.lineStart and lastSeq.lineStop == ID.lineStop and \
        seq.lineStart == lastSeq.lineStart + 1 and seq.lineStart < len(tr[col + 1]) and tr[col + 1][seq.lineStart].isdigit()

    def strip_specials(self, line, offsetStart, offsetStop):
        while True:
            if offsetStart + 1 < len(line) and line[offsetStart + 1] == ' ':
                offsetStart += 2
            elif offsetStart + 2 < len(line) and line[offsetStart + 2] == ' ':
                offsetStart += 3
            else:
                break

        if offsetStop >= 2 and line[offsetStop - 2] == ' ' and offsetStop < len(line) and line[offsetStop].isdigit():
            offsetStop -= 2

        if offsetStop < len(line) and line[offsetStop] == "'":
            if offsetStop >= 3 and line[offsetStop - 3] == '-':
                offsetStop -= 3
            elif offsetStop >= 2 and line[offsetStop - 2] == '-':
                offsetStop -= 2

        if offsetStart and line[offsetStart - 1].isdigit() and offsetStart + 1 < len(line) and line[offsetStart + 1] == '-':
            offsetStart += 2

        if offsetStart and line[offsetStart - 1] == '-':
            if offsetStart + 2 < len(line) and line[offsetStart + 2] == ' ':
                offsetStart += 3
            elif offsetStart + 1 < len(line) and line[offsetStart + 1] == ' ':
                offsetStart += 2

        while offsetStart < len(line) and line[offsetStart] in '_ ':
            offsetStart += 1

        if offsetStart + 1 < len(line) and line[offsetStart + 1] == "'":
            offsetStart += 2

        return offsetStart, offsetStop

    def check_validity(self):
        for last in self.codon:
            while True:
                if 'confidence' not in last.seq:
                    return False

                if 'next' in last:
                    last = last.next
                else:
                    break

        return True

    def process_confidence(self):
        deletes = []
        for i, last in enumerate(self.codon):
            arr = []
            last.type = 'nucleotide'
            while True:
                self.threshold_check(last)
                arr.append(last.seq.confidence)
                if 'next' in last:
                    last = last.next
                else:
                    break

            if not last.id:
                arr[-1] *= 0.95

            if reduce(lambda x, y: x * y, arr) < self.threshold:
                deletes.append(i)

        deletes.reverse()
        for i in deletes:
            del self.codon[i]

    def infer_sequence_type(self, codon):
        last = codon
        typeDict = defaultdict(int)

        while True:
            seq = self.fetch(last.seq)
            label, score = SequenceTag.sequence_type(seq)
            typeDict[label] += score

            if 'next' not in last:
                break

            last = last.next

        [*types] = typeDict.items()
        types.sort(key=lambda xy: xy[1], reverse=True)

        return types[0][0]

    def extract(self, codon):
        last = codon
        dic = Object(seq=[])
        while True:
            dic.seq.append(self.fetch(last.seq))
            if 'id' in last:
                dic.id = self.fetch(last.id)
                break

            if 'next' not in last:
                break

            last = last.next
        return dic.serialize()

    def fetch(self, dic):
        [*lines] = self.text[dic.row][dic.col][dic.lineStart:dic.lineStop]
        lines[-1] = lines[-1][:dic.offsetStop]
        lines[0] = lines[0][dic.offsetStart:]
        return lines


def extract(text, codon):
    last = codon
    dic = Object(seq=[])
    while True:
        dic.seq.append(fetch(text, last.seq))
        if 'id' in last:
            dic.id = fetch(text, last.id)
            break

        if 'next' not in last:
            break

        last = last.next
    return dic.serialize()

def fetch(text, dic):
    [*lines] = text[dic.row][dic.col][dic.lineStart:dic.lineStop]
    lines[-1] = lines[-1][:dic.offsetStop]
    lines[0] = lines[0][dic.offsetStart:]
    return lines


class CodonDetector:

    def predict(self, text=None, threshold=0, pointer=True, html=None, **kwargs):
        if html:
            text = html2text(html)

        return CodonPredictor(text, threshold).predict(pointer=pointer)


instance = CodonDetector()

if __name__ == '__main__':
    ... 
    # regex_predict()
