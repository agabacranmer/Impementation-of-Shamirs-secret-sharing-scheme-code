import random
from typing import List, Tuple
import re
from collections import Counter

class ShamirSecretSharing:
    """A robust implementation of Shamir's Secret Sharing over GF(256)."""

    def __init__(self):
        # Precompute GF(256) multiplication and inverse tables
        self._gf_exp = [0] * 512
        self._gf_log = [0] * 256
        self._init_gf_tables()
    
    def _init_gf_tables(self):
        """Initialize GF(256) log and exp tables using standard AES polynomial."""
        primitive_poly = 0x11b  # x^8 + x^4 + x^3 + x + 1
        
        x = 1
        for i in range(255):
            self._gf_exp[i] = x
            self._gf_log[x] = i
            x <<= 1
            if x & 0x100:
                x ^= primitive_poly
        
        for i in range(255, 512):
            self._gf_exp[i] = self._gf_exp[i - 255]

    def _mult_gf(self, a: int, b: int) -> int:
        """Multiply two numbers in GF(256)."""
        if a == 0 or b == 0:
            return 0
        return self._gf_exp[(self._gf_log[a] + self._gf_log[b]) % 255]

    def _inverse_gf(self, a: int) -> int:
        """Find multiplicative inverse in GF(256)."""
        if a == 0:
            return 0
        return self._gf_exp[255 - self._gf_log[a]]

    def _eval_poly(self, coeffs: List[int], x: int) -> int:
        """Evaluate a polynomial at x using Horner's method."""
        if x == 0:
            return coeffs[0]
        
        result = 0
        for coeff in reversed(coeffs):
            result = self._mult_gf(result, x) ^ coeff
        return result

    def _lagrange_interpolate(self, x_s: List[int], y_s: List[int]) -> int:
        """Find the secret using Lagrange interpolation at x=0."""
        secret = 0
        k = len(x_s)
        
        for i in range(k):
            numerator = 1
            denominator = 1
            
            for j in range(k):
                if i != j:
                    numerator = self._mult_gf(numerator, x_s[j])
                    denominator = self._mult_gf(denominator, x_s[i] ^ x_s[j])
            
            if denominator == 0:
                continue
                
            term = self._mult_gf(y_s[i], self._mult_gf(numerator, self._inverse_gf(denominator)))
            secret ^= term
            
        return secret

    def split_secret(self, secret_text: str, n: int, k: int) -> List[List[Tuple[int, int]]]:
        """Split a text secret into n shares, requiring k to reconstruct."""
        if k > n:
            raise ValueError("Threshold k cannot be greater than number of shares n")
        if k < 1:
            raise ValueError("Threshold k must be at least 1")
        
        secret_bytes = secret_text.encode('utf-8')
        shares = [[] for _ in range(n)]

        for secret_byte in secret_bytes:
            coeffs = [secret_byte] + [random.randint(1, 255) for _ in range(k-1)]
            
            for i in range(n):
                x = i + 1
                y = self._eval_poly(coeffs, x)
                shares[i].append((x, y))
                
        return shares

    def recover_secret_text(self, shares: List[List[Tuple[int, int]]]) -> str:
        """Recover the secret as text with proper error handling."""
        if not shares:
            raise ValueError("No shares provided")
        
        num_bytes = len(shares[0])
        secret_bytes = bytearray()
        
        for share in shares:
            if len(share) != num_bytes:
                raise ValueError("All shares must have the same number of points")
        
        for byte_idx in range(num_bytes):
            x_s = [share[byte_idx][0] for share in shares]
            y_s = [share[byte_idx][1] for share in shares]
            
            secret_byte = self._lagrange_interpolate(x_s, y_s)
            secret_bytes.append(secret_byte)
            
        return secret_bytes.decode('utf-8', errors='replace')

class VigenereCipher:
    """A complete Vigenere cipher implementation with encryption and decryption."""
    
    def __init__(self):
        # English letter frequency (from most to least common)
        self.english_freq = 'ETAOINSHRDLCUMWFGYPBVKJXQZ'
    
    def encrypt(self, plaintext: str, key: str) -> str:
        """
        Encrypt plaintext using Vigenere cipher with the given key.
        
        Args:
            plaintext: The message to encrypt
            key: The encryption key
            
        Returns:
            Encrypted ciphertext
        """
        ciphertext = []
        key = key.upper()
        key_length = len(key)
        key_index = 0
        
        for char in plaintext:
            if char.isalpha():
                is_upper = char.isupper()
                char_upper = char.upper()
                
                # Vigenere encryption: C = (P + K) mod 26
                key_char = key[key_index % key_length]
                encrypted_char = chr((ord(char_upper) - ord('A') + ord(key_char) - ord('A')) % 26 + ord('A'))
                
                if not is_upper:
                    encrypted_char = encrypted_char.lower()
                
                ciphertext.append(encrypted_char)
                key_index += 1
            else:
                ciphertext.append(char)
        
        return ''.join(ciphertext)
    
    def decrypt(self, ciphertext: str, key: str) -> str:
        """
        Decrypt ciphertext using Vigenere cipher with the given key.
        
        Args:
            ciphertext: The encrypted message
            key: The decryption key
            
        Returns:
            Decrypted plaintext
        """
        plaintext = []
        key = key.upper()
        key_length = len(key)
        key_index = 0
        
        for char in ciphertext:
            if char.isalpha():
                is_upper = char.isupper()
                char_upper = char.upper()
                
                # Vigenere decryption: P = (C - K) mod 26
                key_char = key[key_index % key_length]
                decrypted_char = chr((ord(char_upper) - ord(key_char)) % 26 + ord('A'))
                
                if not is_upper:
                    decrypted_char = decrypted_char.lower()
                
                plaintext.append(decrypted_char)
                key_index += 1
            else:
                plaintext.append(char)
        
        return ''.join(plaintext)
    
    def find_repeated_sequences(self, text: str, min_length: int = 3) -> dict:
        """Find repeated sequences in the text to help determine key length."""
        sequences = {}
        text_upper = text.upper()
        clean_text = ''.join(c for c in text_upper if c.isalpha())
        text_length = len(clean_text)
        
        for length in range(min_length, min(20, text_length // 2)):
            for i in range(text_length - length):
                sequence = clean_text[i:i + length]
                if sequence in sequences:
                    sequences[sequence].append(i)
                else:
                    sequences[sequence] = [i]
        
        # Only return sequences that appear more than once
        return {seq: positions for seq, positions in sequences.items() if len(positions) > 1}
    
    def find_key_length(self, sequences: dict) -> int:
        """Determine the most likely key length using Kasiski examination."""
        from math import gcd
        from functools import reduce
        
        distances = []
        for positions in sequences.values():
            for i in range(len(positions)):
                for j in range(i + 1, len(positions)):
                    distance = positions[j] - positions[i]
                    if distance > 0:
                        distances.append(distance)
        
        if not distances:
            return 3  # Default guess
        
        # Find the most common GCD of distances
        gcd_counts = {}
        for dist in distances:
            # Check divisors up to 50
            for divisor in range(2, min(51, dist + 1)):
                if dist % divisor == 0:
                    gcd_counts[divisor] = gcd_counts.get(divisor, 0) + 1
        
        if gcd_counts:
            # Return the divisor with highest count
            most_likely = max(gcd_counts.items(), key=lambda x: x[1])
            return most_likely[0]
        
        return 3  # Fallback
    
    def frequency_analysis(self, text: str) -> str:
        """Find the most likely key character using frequency analysis."""
        if not text:
            return 'A'
        
        freq = Counter(text)
        most_common_char = freq.most_common(1)[0][0]
        
        # Assume most common character corresponds to 'E' in English
        key_shift = (ord(most_common_char) - ord('E')) % 26
        return chr(ord('A') + key_shift)
    
    def rate_plaintext(self, text: str) -> int:
        """Rate how English-like the plaintext is."""
        text_upper = text.upper()
        common_words = ['THE', 'AND', 'ING', 'HER', 'HAT', 'HIS', 'THAT', 'WAS', 'FOR', 'ARE', 'WITH', 'YOU', 'HAVE', 'THIS']
        score = 0
        
        for word in common_words:
            score += text_upper.count(word) * len(word)
        
        # Bonus for common English letter pairs
        common_pairs = ['TH', 'HE', 'IN', 'ER', 'AN', 'RE', 'ON', 'AT']
        for pair in common_pairs:
            score += text_upper.count(pair) * 2
            
        return score
    
    def crack_vigenere(self, ciphertext: str) -> dict:
        """Crack Vigenere cipher and return key, plaintext, and confidence."""
        # Clean the ciphertext (keep only letters for analysis)
        clean_ciphertext = ''.join(c for c in ciphertext.upper() if c.isalpha())
        
        if len(clean_ciphertext) < 20:
            return {
                'success': False,
                'error': 'Ciphertext too short for analysis (need at least 20 characters)'
            }
        
        # Step 1: Find repeated sequences
        sequences = self.find_repeated_sequences(ciphertext)
        
        # Step 2: Determine key length
        key_length = self.find_key_length(sequences)
        
        # Step 3: Break each column to find key
        best_key = ""
        best_plaintext = ""
        best_score = -1
        
        # Try key lengths around the estimated length
        for test_length in range(max(3, key_length - 2), min(20, key_length + 3)):
            key_candidate = ""
            
            # Find each key character
            for i in range(test_length):
                column = clean_ciphertext[i::test_length]
                key_char = self.frequency_analysis(column)
                key_candidate += key_char
            
            # Decrypt with this key
            plaintext_candidate = self.decrypt(ciphertext, key_candidate)
            score = self.rate_plaintext(plaintext_candidate)
            
            if score > best_score:
                best_score = score
                best_key = key_candidate
                best_plaintext = plaintext_candidate
        
        return {
            'success': True,
            'key': best_key,
            'key_length': len(best_key),
            'plaintext': best_plaintext,
            'confidence': min(100, max(0, best_score // 2))
        }

def demonstrate_secret_sharing():
    """Demonstrate the secret sharing system."""
    sss = ShamirSecretSharing()
    
    print("\n" + "="*50)
    print("SECRET SHARING DEMONSTRATION")
    print("="*50)
    
    # Use a secret from user input or default
    secret = input("Enter a secret to share (or press Enter for default): ").strip()
    if not secret:
        secret = "CTF{SHARING_IS_CARING}"
    
    print(f"Original secret: {secret}")
    
    # Get sharing parameters from user
    try:
        n = int(input("Enter number of shares to create (default 5): ") or "5")
        k = int(input("Enter number of shares needed to recover (default 3): ") or "3")
    except ValueError:
        n, k = 5, 3
        print("Using default values: 5 shares, 3 needed to recover")
    
    # Split into shares
    shares = sss.split_secret(secret, n, k)
    print(f"\nSecret split into {n} shares (need {k} to recover)")
    
    # Show first few points of each share
    print("\nShare previews (first 3 points each):")
    for i, share in enumerate(shares):
        print(f"Share {i+1}: {share[:3]}...")
    
    # Test recovery
    print(f"\nTesting recovery with {k} shares...")
    recovered = sss.recover_secret_text(shares[:k])
    print(f"Recovered secret: {recovered}")
    print(f"✅ Success: {recovered == secret}")
    
    return True

def main():
    """Main function with user interaction."""
    print("=" * 60)
    print("THE CIPHER CHRONICLES: CRYPTO-SLEUTHING MISSION")
    print("=" * 60)
    print("Team: The Secret Sharers")
    print("=" * 60)
    
    vigenere = VigenereCipher()
    
    while True:
        print("\n📋 MAIN MENU")
        print("-" * 50)
        print("1. 🔐 Encrypt a message with Vigenere cipher")
        print("2. 🔓 Decrypt a message with Vigenere cipher") 
        print("3. 🔍 Crack Vigenere cipher (auto-decrypt)")
        print("4. 🔗 Demonstrate Secret Sharing")
        print("5. 🚪 Exit")
        
        choice = input("\nEnter your choice (1-5): ").strip()
        
        if choice == '1':
            print("\n🔐 VIGENERE ENCRYPTION")
            print("-" * 30)
            
            plaintext = input("Enter the plaintext to encrypt: ").strip()
            if not plaintext:
                print("Please enter some text to encrypt.")
                continue
                
            key = input("Enter the encryption key: ").strip()
            if not key:
                print("Please enter an encryption key.")
                continue
            
            # Validate key contains only letters
            if not all(c.isalpha() for c in key):
                print("Key must contain only letters.")
                continue
            
            ciphertext = vigenere.encrypt(plaintext, key)
            print(f"\n✅ ENCRYPTION SUCCESSFUL!")
            print(f"📝 Plaintext: {plaintext}")
            print(f"🔑 Key: {key.upper()}")
            print(f"🔐 Ciphertext: {ciphertext}")
            
            # Show encryption example
            print(f"\n💡 Encryption example:")
            print(f"   First few characters: {plaintext[:20]} -> {ciphertext[:20]}")
            
        elif choice == '2':
            print("\n🔓 VIGENERE DECRYPTION")
            print("-" * 30)
            
            ciphertext = input("Enter the ciphertext to decrypt: ").strip()
            if not ciphertext:
                print("Please enter some ciphertext.")
                continue
                
            key = input("Enter the decryption key: ").strip()
            if not key:
                print("Please enter a decryption key.")
                continue
            
            # Validate key contains only letters
            if not all(c.isalpha() for c in key):
                print("Key must contain only letters.")
                continue
            
            plaintext = vigenere.decrypt(ciphertext, key)
            print(f"\n✅ DECRYPTION SUCCESSFUL!")
            print(f"🔐 Ciphertext: {ciphertext}")
            print(f"🔑 Key: {key.upper()}")
            print(f"📝 Plaintext: {plaintext}")
            
            # Look for CTF flag
            if 'CTF{' in plaintext:
                flag_match = re.search(r'CTF\{[^}]+\}', plaintext)
                if flag_match:
                    print(f"🚩 FLAG FOUND: {flag_match.group()}")
            
        elif choice == '3':
            print("\n🔍 VIGENERE CIPHER CRACKER")
            print("-" * 30)
            
            ciphertext = input("Enter the ciphertext to crack: ").strip()
            if not ciphertext:
                print("Please enter some ciphertext.")
                continue
                
            print("\n🔍 Analyzing ciphertext...")
            result = vigenere.crack_vigenere(ciphertext)
            
            if result['success']:
                print("\n🎉 CIPHER CRACKED!")
                print(f"🔑 Discovered Key: {result['key']}")
                print(f"📏 Key Length: {result['key_length']}")
                print(f"📝 Decrypted Text: {result['plaintext']}")
                print(f"📊 Confidence: {result['confidence']}%")
                
                # Look for CTF flag
                if 'CTF{' in result['plaintext']:
                    flag_match = re.search(r'CTF\{[^}]+\}', result['plaintext'])
                    if flag_match:
                        print(f"🚩 FLAG FOUND: {flag_match.group()}")
            else:
                print(f"❌ Analysis failed: {result['error']}")
                print("Try using a longer ciphertext or check if it's really a Vigenere cipher.")
                
        elif choice == '4':
            print("\n🔗 SECRET SHARING SYSTEM")
            print("-" * 30)
            
            try:
                demonstrate_secret_sharing()
                print("\n✅ Secret Sharing demonstration completed!")
            except Exception as e:
                print(f"❌ Secret Sharing error: {e}")
                
        elif choice == '5':
            print("\n👋 Thank you for using The Cipher Chronicles!")
            print("Goodbye! 🎯")
            break
            
        else:
            print("❌ Invalid choice. Please enter 1-5.")
        
        # Ask if user wants to continue
        if choice in ['1', '2', '3', '4']:
            continue_choice = input("\nPress Enter to continue or 'q' to quit: ").strip().lower()
            if continue_choice == 'q':
                print("Goodbye! 🎯")
                break

if __name__ == "__main__":
    main()
